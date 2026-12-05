// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

/// @title LeanPcs8288Verifier
/// @notice Verified on-chain EIP-8288 + leanPCS (WHIR over KoalaBear^5) batch verifier.
/// @dev Supports 128-bit production soundness profiles (MCA-128 default, Johnson-128, and M1-Demo)
///      using SWAR packed uint256 arithmetic (5 x 31-bit KoalaBear limbs at 32-bit lanes)
///      over F_{p^5} = F_p[X] / (X^5 + X^2 - 1), p = 2130706433.
///      Caches verified `depsHash` in EIP-1153 transient storage slot 0x8288.
contract LeanPcs8288Verifier {
    uint256 internal constant SLOT_DEPS_HASH = 0x8288;
    uint256 internal constant SLOT_CLAIM_COUNT = 0x8289;
    uint256 internal constant SLOT_PROFILE_ID = 0x828a;

    uint8 public constant PROFILE_M1_TOY = 0;
    uint8 public constant PROFILE_MCA_128 = 1;
    uint8 public constant PROFILE_JOHNSON_128 = 2;

    uint256 internal constant P = 2130706433; // 2^31 - 2^24 + 1 = 0x7f000001
    uint256 internal constant TWO_P = 4261412866; // 2 * P
    uint256 internal constant P5 = 0x0000000000000000000000007f0000017f0000017f0000017f0000017f000001;
    uint256 internal constant BIAS5 = 0x00000000000000000000000000ffffff00ffffff00ffffff00ffffff00ffffff;
    uint256 internal constant SIGN5 = 0x0000000000000000000000008000000080000000800000008000000080000000;
    uint256 internal constant OFF5 = 22699549518137917445; // 5 * P * P

    uint256 internal constant OMEGA_7  = 699882112;
    uint256 internal constant OMEGA_11 = 2000983452;
    uint256 internal constant OMEGA_15 = 1168510561;
    uint256 internal constant OMEGA_16 = 1848593786;
    uint256 internal constant OMEGA_18 = 1816824389;
    uint256 internal constant OMEGA_19 = 339671193;
    uint256 internal constant OMEGA_21 = 1213133211;
    uint256 internal constant OMEGA_22 = 542991299;

    uint256 internal constant INV_16 = 1997537281;
    uint256 internal constant INV_ZETA_BITREV_LUT = 0x7624296544765fdc5751de1f572031df16cd01b767b1c9b100feffff00000001;

    error InvalidClaimCount();
    error InvalidProfile();
    error InvalidWhirProof();
    error UnapprovedDepsHash();
    error InvalidClaimsBlob();

    event BatchVerified(bytes32 indexed depsHash, uint32 indexed claimCount, uint8 profileId);
    event ClaimsIndexed(bytes32 indexed depsHash, uint32 claimCount);

    function verifiedDepsHash() external view returns (bytes32 depsHash) {
        assembly {
            depsHash := tload(SLOT_DEPS_HASH)
        }
    }

    function verifiedClaimCount() external view returns (uint256 count) {
        assembly {
            count := tload(SLOT_CLAIM_COUNT)
        }
    }

    function verifiedProfileId() external view returns (uint8 pid) {
        assembly {
            pid := tload(SLOT_PROFILE_ID)
        }
    }

    function isClaimApproved(bytes32 claimHash) external view returns (bool approved) {
        assembly {
            let depsHash := tload(SLOT_DEPS_HASH)
            if iszero(iszero(depsHash)) {
                mstore(0x00, depsHash)
                mstore(0x20, claimHash)
                approved := iszero(iszero(tload(keccak256(0x00, 0x40))))
            }
        }
    }

    function indexApprovedClaims(bytes calldata claimsBlob) external {
        bytes32 depsHash;
        uint256 claimCount;
        assembly {
            depsHash := tload(SLOT_DEPS_HASH)
            claimCount := tload(SLOT_CLAIM_COUNT)
        }
        if (depsHash == bytes32(0) || claimCount == 0) revert UnapprovedDepsHash();
        if (claimsBlob.length != claimCount * 96) revert InvalidClaimsBlob();
        if (keccak256(claimsBlob) != depsHash) revert InvalidClaimsBlob();

        assembly {
            let base := claimsBlob.offset
            let end := add(base, claimsBlob.length)
            let scratch := mload(0x40)
            for { let p := base } lt(p, end) { p := add(p, 96) } {
                calldatacopy(scratch, p, 96)
                let claimHash := keccak256(scratch, 96)
                mstore(0x00, depsHash)
                mstore(0x20, claimHash)
                tstore(keccak256(0x00, 0x40), 1)
            }
        }
        emit ClaimsIndexed(depsHash, uint32(claimCount));
    }

    /// @notice Canonical EIP-8288 batch verification using the 128-bit MCA production profile (profileId = 1).
    function verify8288Batch(
        bytes32 depsHash,
        uint32 claimCount,
        bytes calldata whirProof
    ) external returns (bool) {
        return verify8288BatchProfile(depsHash, claimCount, PROFILE_MCA_128, whirProof);
    }

    /// @notice Verifies a leanPCS WHIR over KoalaBear^5 batch proof under a selected soundness profile
    ///         (0 = M1-Toy, 1 = MCA-128, 2 = Johnson-128) and caches `depsHash` in slot `0x8288`.
    function verify8288BatchProfile(
        bytes32 depsHash,
        uint32 claimCount,
        uint8 profileId,
        bytes calldata whirProof
    ) public returns (bool) {
        if (claimCount == 0 || depsHash == bytes32(0)) revert InvalidClaimCount();
        if (profileId > PROFILE_JOHNSON_128) revert InvalidProfile();

        bool ok = _verifyWhirCalldata(depsHash, claimCount, profileId, whirProof);
        if (!ok) revert InvalidWhirProof();

        assembly {
            tstore(SLOT_DEPS_HASH, depsHash)
            tstore(SLOT_CLAIM_COUNT, claimCount)
            tstore(SLOT_PROFILE_ID, profileId)
        }
        emit BatchVerified(depsHash, claimCount, profileId);
        return true;
    }

    function _verifyWhirCalldata(
        bytes32 depsHash,
        uint32 claimCount,
        uint8 profileId,
        bytes calldata whirProof
    ) internal pure returns (bool ok) {
        assembly {
            // Fixed memory map:
            // 0x00..0x3f     : Keccak scratchpad
            // 0x80..0xff     : transcript/header scratch
            // 0x100..0x23f   : 320B raw coset leaf buffer
            // 0x240..0x43f   : 16 * 32B coset fold buffer
            // 0x440..0x6bf   : allAlphas[0..19] (20 * 32B)
            // 0x6c0..0x73f   : oodPoints[0..3] (4 * 32B)
            // 0x740..0x7bf   : gammas[0..3] (4 * 32B)
            // 0x7c0..0x8ff   : gammaPub, cdEnd, cFinal, curRoot, claim, state, yOodNext, nextRoot, yPub0, yPub1
            // 0x900..0x99f   : alphaUnpacked[0..4] (5 * 32B)
            // 0x9a0..0xa3f   : sumUVUnpacked[0..4] (5 * 32B)
            // 0xa40..0xaff   : mu0, finalVars, powShift, q0, q1, q2
            // 0x1000..0x19ff : qIndices[0..79]
            // 0x1a00..0x23ff : shiftPts0[0..79]
            // 0x2400..0x2dff : shiftPts1[0..79]
            // 0x3800..0x41ff : activeIdx[0..79]
            // 0x4200..0x4bff : activeHash[0..79]
            // 0x4c00..0x55ff : foldedVals[0..79]
            // 0x5600..0x5dff : finalCoeffs[0..63]
            // 0x5e00..0x63ff : finalCoeffs absorb scratch
            // 0x6400..0x6bff : xBase[0..55] (hotspot 3 pre-loop scratch)
            // 0xc00..0xdbf   : V5 kernel scratch (c limbs 0xc00..0xc80, f limbs 0xca0..0xd20, c5..c8 0xd40..0xda0)
            // 0x6c00..0x72ff : invX[0..55] / batch-invert prefix scratch

            function fpPow(base, exponent) -> res {
                res := 1
                let cur := mod(base, P)
                let e := exponent
                for {} gt(e, 0) {} {
                    if and(e, 1) {
                        res := mulmod(res, cur, P)
                    }
                    cur := mulmod(cur, cur, P)
                    e := shr(1, e)
                }
            }

            // Unrolled addition chain for x^(P-2) = x^0x7effffff mod P (31 mulmods, zero loop)
            function fpInvP(x) -> inv {
                let x2 := mulmod(x, x, P)
                let x3 := mulmod(x2, x, P)
                let x6 := mulmod(x3, x3, P)
                let x7 := mulmod(x6, x, P) // 2^3 - 1
                let t := mulmod(x7, x7, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                let x3f := mulmod(t, x7, P) // 2^6 - 1
                let x7e := mulmod(x3f, x3f, P) // 0x7e
                t := mulmod(x3f, x3f, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                let xfff := mulmod(t, x3f, P) // 2^12 - 1
                t := mulmod(xfff, xfff, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                t := mulmod(t, t, P)
                let xffffff := mulmod(t, xfff, P) // 2^24 - 1
                t := x7e
                for { let i := 0 } lt(i, 24) { i := add(i, 1) } {
                    t := mulmod(t, t, P)
                }
                inv := mulmod(t, xffffff, P)
            }

            // Nibble-reversal LUT: nibble i of 0xf7b3d591e6a2c480 holds bitRev4(i).
            // Reverses the low 20 bits via 5 lookups, then shifts down to `bits`.
            // (Hotspot 3: replaces the per-query bitRev loop, ~17 iters, in foldCoset4.)
            function bitRev(x, bits) -> r {
                let lut := 0xf7b3d591e6a2c480
                let t := or(
                    shl(16, and(shr(shl(2, and(x, 15)), lut), 15)),
                    or(
                        shl(12, and(shr(shl(2, and(shr(4, x), 15)), lut), 15)),
                        or(
                            shl(8, and(shr(shl(2, and(shr(8, x), 15)), lut), 15)),
                            or(
                                shl(4, and(shr(shl(2, and(shr(12, x), 15)), lut), 15)),
                                and(shr(shl(2, and(shr(16, x), 15)), lut), 15)
                            )
                        )
                    )
                )
                r := shr(sub(20, bits), t)
            }

            function fp5Add(a, b) -> r {
                let s := add(a, b)
                let borrow := shr(31, and(add(s, BIAS5), SIGN5))
                r := sub(s, mul(borrow, P))
            }

            function fp5Sub(a, b) -> r {
                let s := sub(add(a, P5), b)
                let borrow := shr(31, and(add(s, BIAS5), SIGN5))
                r := sub(s, mul(borrow, P))
            }

            function fp5Scale(a, s) -> r {
                let r0 := mulmod(and(a, 0xffffffff), s, P)
                let r1 := mulmod(and(shr(32, a), 0xffffffff), s, P)
                let r2 := mulmod(and(shr(64, a), 0xffffffff), s, P)
                let r3 := mulmod(and(shr(96, a), 0xffffffff), s, P)
                let r4 := mulmod(shr(128, a), s, P)
                r := or(r0, or(shl(32, r1), or(shl(64, r2), or(shl(96, r3), shl(128, r4)))))
            }

            function fp5Mul(a, b) -> r {
                let a0 := and(a, 0xffffffff)
                let a1 := and(shr(32, a), 0xffffffff)
                let a2 := and(shr(64, a), 0xffffffff)
                let a3 := and(shr(96, a), 0xffffffff)
                let a4 := shr(128, a)
                let b0 := and(b, 0xffffffff)
                let b1 := and(shr(32, b), 0xffffffff)
                let b2 := and(shr(64, b), 0xffffffff)
                let b3 := and(shr(96, b), 0xffffffff)
                let b4 := shr(128, b)

                let c5 := add(add(mul(a1, b4), mul(a2, b3)), add(mul(a3, b2), mul(a4, b1)))
                let c6 := add(add(mul(a2, b4), mul(a3, b3)), mul(a4, b2))
                let c7 := add(mul(a3, b4), mul(a4, b3))
                let c8 := mul(a4, b4)

                let r0 := mod(sub(add(add(OFF5, mul(a0, b0)), c5), c8), P)
                let r1 := mod(add(add(mul(a0, b1), mul(a1, b0)), c6), P)
                let r2 := mod(add(sub(add(OFF5, add(add(mul(a0, b2), mul(a1, b1)), mul(a2, b0))), c5), add(c7, c8)), P)
                let r3 := mod(add(sub(add(OFF5, add(add(mul(a0, b3), mul(a1, b2)), add(mul(a2, b1), mul(a3, b0)))), c6), c8), P)
                let r4 := mod(sub(add(OFF5, add(add(add(mul(a0, b4), mul(a1, b3)), add(mul(a2, b2), mul(a3, b1))), mul(a4, b0))), c7), P)
                r := or(r0, or(shl(32, r1), or(shl(64, r2), or(shl(96, r3), shl(128, r4)))))
            }

            function sampleFp5(h) -> w {
                let m50 := 0x3ffffffffffff
                let l0 := mod(and(h, m50), P)
                let l1 := mod(and(shr(50, h), m50), P)
                let l2 := mod(and(shr(100, h), m50), P)
                let l3 := mod(and(shr(150, h), m50), P)
                let l4 := mod(and(shr(200, h), m50), P)
                w := or(l0, or(shl(32, l1), or(shl(64, l2), or(shl(96, l3), shl(128, l4)))))
            }

            function readFp5(ptr, endPtr) -> w, nextPtr, good {
                nextPtr := add(ptr, 20)
                if gt(nextPtr, endPtr) { leave }
                w := shr(96, calldataload(ptr))
                if or(and(w, SIGN5), and(add(w, BIAS5), SIGN5)) { leave }
                good := 1
            }

            function squeezeFp5(st) -> w, nextSt {
                mstore(0x00, st)
                mstore8(0x20, 0x01)
                let h := keccak256(0x00, 33)
                mstore8(0x20, 0x00)
                nextSt := keccak256(0x00, 33)
                w := sampleFp5(h)
            }

            function squeezeIndices(st, count, mask) -> nextSt {
                nextSt := st
                let found := 0
                for {} lt(found, count) {} {
                    mstore(0x00, nextSt)
                    mstore8(0x20, 0x02)
                    let h := keccak256(0x00, 33)
                    mstore8(0x20, 0x00)
                    nextSt := keccak256(0x00, 33)
                    for { let slot := 0 } and(lt(slot, 16), lt(found, count)) { slot := add(slot, 1) } {
                        let cand := and(shr(mul(slot, 16), h), mask)
                        let dup := 0
                        for { let k := 0 } lt(k, found) { k := add(k, 1) } {
                            if eq(mload(add(0x1000, shl(5, k))), cand) {
                                dup := 1
                                break
                            }
                        }
                        if iszero(dup) {
                            mstore(add(0x1000, shl(5, found)), cand)
                            found := add(found, 1)
                        }
                    }
                }
            }

            function verifyMultiproof(root, depth, numQ, ptr, endPtr) -> nextPtr, good {
                // Sort (activeIdx at 0x3800, activeHash at 0x4200)
                for { let i := 1 } lt(i, numQ) { i := add(i, 1) } {
                    let keyIdx := mload(add(0x3800, shl(5, i)))
                    let keyHash := mload(add(0x4200, shl(5, i)))
                    let j := i
                    for {} gt(j, 0) {} {
                        let prevIdx := mload(add(0x3800, shl(5, sub(j, 1))))
                        if iszero(gt(prevIdx, keyIdx)) { break }
                        mstore(add(0x3800, shl(5, j)), prevIdx)
                        mstore(add(0x4200, shl(5, j)), mload(add(0x4200, shl(5, sub(j, 1)))))
                        j := sub(j, 1)
                    }
                    mstore(add(0x3800, shl(5, j)), keyIdx)
                    mstore(add(0x4200, shl(5, j)), keyHash)
                }

                if gt(add(ptr, 2), endPtr) { leave }
                let numSib := shr(240, calldataload(ptr))
                let sibPtr := add(ptr, 2)
                let sibEnd := add(sibPtr, shl(5, numSib))
                if gt(sibEnd, endPtr) { leave }

                let activeLen := numQ
                for { let d := 0 } lt(d, depth) { d := add(d, 1) } {
                    let outLen := 0
                    let i := 0
                    for {} lt(i, activeLen) {} {
                        let idx := mload(add(0x3800, shl(5, i)))
                        let h := mload(add(0x4200, shl(5, i)))
                        let parent := shr(1, idx)
                        let hasSib := 0
                        if lt(add(i, 1), activeLen) {
                            let nextIdx := mload(add(0x3800, shl(5, add(i, 1))))
                            if eq(shr(1, nextIdx), parent) {
                                hasSib := 1
                                mstore(0x00, h)
                                mstore(0x20, mload(add(0x4200, shl(5, add(i, 1)))))
                                mstore(add(0x3800, shl(5, outLen)), parent)
                                mstore(add(0x4200, shl(5, outLen)), keccak256(0x00, 0x40))
                                outLen := add(outLen, 1)
                                i := add(i, 2)
                            }
                        }
                        if iszero(hasSib) {
                            if iszero(lt(sibPtr, sibEnd)) { leave }
                            let sib := calldataload(sibPtr)
                            sibPtr := add(sibPtr, 32)
                            switch and(idx, 1)
                            case 0 {
                                mstore(0x00, h)
                                mstore(0x20, sib)
                            }
                            default {
                                mstore(0x00, sib)
                                mstore(0x20, h)
                            }
                            mstore(add(0x3800, shl(5, outLen)), parent)
                            mstore(add(0x4200, shl(5, outLen)), keccak256(0x00, 0x40))
                            outLen := add(outLen, 1)
                            i := add(i, 1)
                        }
                    }
                    activeLen := outLen
                }

                if or(iszero(eq(sibPtr, sibEnd)), iszero(eq(activeLen, 1))) { leave }
                if or(iszero(eq(mload(0x3800), 0)), iszero(eq(mload(0x4200), root))) { leave }
                nextPtr := sibEnd
                good := 1
            }

            // Montgomery batch inversion (hotspot 3): inverts the q values stored
            // at xMem, writing the inverses into prefMem (which doubles as the
            // prefix-product scratch). One fpInvP per round instead of one per query.
            // Requires all xMem values nonzero (here: powers of a root of unity).
            function batchInvert(xMem, prefMem, q) {
                let acc := 1
                for { let i := 0 } lt(i, q) { i := add(i, 1) } {
                    mstore(add(prefMem, shl(5, i)), acc)
                    acc := mulmod(acc, mload(add(xMem, shl(5, i))), P)
                }
                acc := fpInvP(acc)
                for { let i := q } gt(i, 0) {} {
                    i := sub(i, 1)
                    let invXi := mulmod(acc, mload(add(prefMem, shl(5, i))), P)
                    acc := mulmod(acc, mload(add(xMem, shl(5, i))), P)
                    mstore(add(prefMem, shl(5, i)), invXi)
                }
            }

            // Hotspot (4): foldButterfly is inlined into the pairs loop, with the
            // stage alpha held in stack vars (a0..a4, unpacked once per stage
            // instead of reloaded from 0x900..0x980 per butterfly), and lazy
            // reduction on the butterfly differences: t_k is stored unreduced
            // (t_k = dk + 2P - sk < 3P). The final limb mods make the result
            // identical, since every downstream use of t_k is linear mod P and
            // all intermediates stay far below 2^256. The k-loop itself is kept
            // (naive unrolling measured slower: stack pressure beats the saved
            // loop overhead), and Karatsuba does not pay on the EVM (a 5-gas
            // MUL saved costs several 3-gas ADDs). The old foldButterfly
            // function is removed; its math is unchanged, only inlined.
            function foldCoset4(xBase, invX, alphaBaseMem) -> foldedVal, nextPt {
                nextPt := mulmod(xBase, xBase, P)
                nextPt := mulmod(nextPt, nextPt, P)
                nextPt := mulmod(nextPt, nextPt, P)
                nextPt := mulmod(nextPt, nextPt, P)

                for { let s := 0 } lt(s, 4) { s := add(s, 1) } {
                    let pairs := shl(sub(3, s), 1)
                    let alpha := mload(add(alphaBaseMem, shl(5, s)))
                    let a0 := and(alpha, 0xffffffff)
                    let a1 := and(shr(32, alpha), 0xffffffff)
                    let a2 := and(shr(64, alpha), 0xffffffff)
                    let a3 := and(shr(96, alpha), 0xffffffff)
                    let a4 := shr(128, alpha)

                    for { let j := 0 } lt(j, pairs) { j := add(j, 1) } {
                        let u := mload(add(0x240, shl(6, j)))
                        let v := mload(add(0x260, shl(6, j)))
                        let iz := and(shr(shl(5, j), INV_ZETA_BITREV_LUT), 0xffffffff)
                        let yInv := mulmod(invX, iz, P)
                        // --- inlined foldButterfly(u, v, yInv) ---
                        for { let k := 0 } lt(k, 5) { k := add(k, 1) } {
                            let sh := shl(5, k)
                            let uk := and(shr(sh, u), 0xffffffff)
                            let vk := and(shr(sh, v), 0xffffffff)
                            let sk := add(uk, vk)
                            mstore(add(0x9a0, sh), sk)
                            let dk := mulmod(sub(add(uk, P), vk), yInv, P)
                            mstore(add(0xb00, sh), sub(add(dk, TWO_P), sk))
                        }
                        let t0 := mload(0xb00)
                        let t1 := mload(0xb20)
                        let t2 := mload(0xb40)
                        let t3 := mload(0xb60)
                        let t4 := mload(0xb80)
                        let c5 := add(add(mul(a1, t4), mul(a2, t3)), add(mul(a3, t2), mul(a4, t1)))
                        let c6 := add(add(mul(a2, t4), mul(a3, t3)), mul(a4, t2))
                        let c7 := add(mul(a3, t4), mul(a4, t3))
                        let c8 := mul(a4, t4)
                        let r0 := mod(sub(add(add(OFF5, mload(0x9a0)), add(mul(a0, t0), c5)), c8), P)
                        let r1 := mod(add(mload(0x9c0), add(add(mul(a0, t1), mul(a1, t0)), c6)), P)
                        let r2 := mod(add(sub(add(OFF5, add(mload(0x9e0), add(add(mul(a0, t2), mul(a1, t1)), mul(a2, t0)))), c5), add(c7, c8)), P)
                        let r3 := mod(add(sub(add(OFF5, add(mload(0xa00), add(add(mul(a0, t3), mul(a1, t2)), add(mul(a2, t1), mul(a3, t0))))), c6), c8), P)
                        let r4 := mod(sub(add(OFF5, add(mload(0xa20), add(add(add(mul(a0, t4), mul(a1, t3)), add(mul(a2, t2), mul(a3, t1))), mul(a4, t0)))), c7), P)
                        mstore(add(0x240, shl(5, j)), or(r0, or(shl(32, r1), or(shl(64, r2), or(shl(96, r3), shl(128, r4))))))
                    }
                    invX := mulmod(invX, invX, P)
                }
                foldedVal := fp5Scale(mload(0x240), INV_16)
            }

            function evalPowKernel(alphaStartMem, count, z) -> acc {
                acc := 1
                let zPow := z
                for { let i := 0 } lt(i, count) { i := add(i, 1) } {
                    let a := mload(add(alphaStartMem, shl(5, i)))
                    let factor := fp5Add(1, fp5Mul(a, fp5Sub(zPow, 1)))
                    switch i
                    case 0 { acc := factor }
                    default { acc := fp5Mul(acc, factor) }
                    if lt(add(i, 1), count) {
                        zPow := fp5Mul(zPow, zPow)
                    }
                }
            }

            function evalPowKernelBase(alphaStartMem, count, zBase) -> acc {
                acc := 1
                let zPow := mod(zBase, P)
                for { let i := 0 } lt(i, count) { i := add(i, 1) } {
                    let a := mload(add(alphaStartMem, shl(5, i)))
                    let zMinus1 := addmod(zPow, sub(P, 1), P)
                    let r0 := addmod(mulmod(and(a, 0xffffffff), zMinus1, P), 1, P)
                    let r1 := mulmod(and(shr(32, a), 0xffffffff), zMinus1, P)
                    let r2 := mulmod(and(shr(64, a), 0xffffffff), zMinus1, P)
                    let r3 := mulmod(and(shr(96, a), 0xffffffff), zMinus1, P)
                    let r4 := mulmod(shr(128, a), zMinus1, P)
                    let factor := or(r0, or(shl(32, r1), or(shl(64, r2), or(shl(96, r3), shl(128, r4)))))
                    switch i
                    case 0 { acc := factor }
                    default { acc := fp5Mul(acc, factor) }
                    if lt(add(i, 1), count) {
                        zPow := mulmod(zPow, zPow, P)
                    }
                }
            }

            // V5 (Rung 1): memory-resident evalPowKernelBase for the fixed
            // counts 14 / 10. The fp5 multiply keeps its limbs in fixed memory
            // slots (0xc00..0xda0, documented in the memory map) instead of
            // the stack: with ~30 live values the via-IR codegen spills around
            // every fp5Mul call (~1,340 gas/call with varying operands), while
            // the memory version measures ~13.5k/9.5k per 14-/10-call vs
            // ~22.3k/15.4k looped. Math is identical to evalPowKernelBase
            // (same factor limbs, same fp5Mul limb formulas, same reductions).
            // The generic looped function is kept for other counts (M1 toy).
function evalPowKernelBaseV5_14(alphaStartMem, zBase) -> ac {
    let zp := mod(zBase, P)
    for { let i := 0 } lt(i, 14) { i := add(i, 1) } {
        let a := mload(add(alphaStartMem, shl(5, i)))
        let zm1 := addmod(zp, sub(P, 1), P)
        mstore(0xca0, addmod(mulmod(and(a, 0xffffffff), zm1, P), 1, P))
        mstore(0xcc0, mulmod(and(shr(32, a), 0xffffffff), zm1, P))
        mstore(0xce0, mulmod(and(shr(64, a), 0xffffffff), zm1, P))
        mstore(0xd00, mulmod(and(shr(96, a), 0xffffffff), zm1, P))
        mstore(0xd20, mulmod(shr(128, a), zm1, P))
        switch i
        case 0 {
            mstore(0xc00, mload(0xca0))
            mstore(0xc20, mload(0xcc0))
            mstore(0xc40, mload(0xce0))
            mstore(0xc60, mload(0xd00))
            mstore(0xc80, mload(0xd20))
        }
        default {
            mstore(0xd40, add(add(mul(mload(0xc20), mload(0xd20)), mul(mload(0xc40), mload(0xd00))), add(mul(mload(0xc60), mload(0xce0)), mul(mload(0xc80), mload(0xcc0)))))
            mstore(0xd60, add(add(mul(mload(0xc40), mload(0xd20)), mul(mload(0xc60), mload(0xd00))), mul(mload(0xc80), mload(0xce0))))
            mstore(0xd80, add(mul(mload(0xc60), mload(0xd20)), mul(mload(0xc80), mload(0xd00))))
            mstore(0xda0, mul(mload(0xc80), mload(0xd20)))
            let d0 := mod(sub(add(add(OFF5, mul(mload(0xc00), mload(0xca0))), mload(0xd40)), mload(0xda0)), P)
            let d1 := mod(add(add(mul(mload(0xc00), mload(0xcc0)), mul(mload(0xc20), mload(0xca0))), mload(0xd60)), P)
            let d2 := mod(add(sub(add(OFF5, add(add(mul(mload(0xc00), mload(0xce0)), mul(mload(0xc20), mload(0xcc0))), mul(mload(0xc40), mload(0xca0)))), mload(0xd40)), add(mload(0xd80), mload(0xda0))), P)
            let d3 := mod(add(sub(add(OFF5, add(add(mul(mload(0xc00), mload(0xd00)), mul(mload(0xc20), mload(0xce0))), add(mul(mload(0xc40), mload(0xcc0)), mul(mload(0xc60), mload(0xca0))))), mload(0xd60)), mload(0xda0)), P)
            let d4 := mod(sub(add(OFF5, add(add(add(mul(mload(0xc00), mload(0xd20)), mul(mload(0xc20), mload(0xd00))), add(mul(mload(0xc40), mload(0xce0)), mul(mload(0xc60), mload(0xcc0)))), mul(mload(0xc80), mload(0xca0)))), mload(0xd80)), P)
            mstore(0xc00, d0)
            mstore(0xc20, d1)
            mstore(0xc40, d2)
            mstore(0xc60, d3)
            mstore(0xc80, d4)
        }
        if lt(add(i, 1), 14) { zp := mulmod(zp, zp, P) }
    }
    ac := or(mload(0xc00), or(shl(32, mload(0xc20)), or(shl(64, mload(0xc40)), or(shl(96, mload(0xc60)), shl(128, mload(0xc80))))))
}

function evalPowKernelBaseV5_10(alphaStartMem, zBase) -> ac {
    let zp := mod(zBase, P)
    for { let i := 0 } lt(i, 10) { i := add(i, 1) } {
        let a := mload(add(alphaStartMem, shl(5, i)))
        let zm1 := addmod(zp, sub(P, 1), P)
        mstore(0xca0, addmod(mulmod(and(a, 0xffffffff), zm1, P), 1, P))
        mstore(0xcc0, mulmod(and(shr(32, a), 0xffffffff), zm1, P))
        mstore(0xce0, mulmod(and(shr(64, a), 0xffffffff), zm1, P))
        mstore(0xd00, mulmod(and(shr(96, a), 0xffffffff), zm1, P))
        mstore(0xd20, mulmod(shr(128, a), zm1, P))
        switch i
        case 0 {
            mstore(0xc00, mload(0xca0))
            mstore(0xc20, mload(0xcc0))
            mstore(0xc40, mload(0xce0))
            mstore(0xc60, mload(0xd00))
            mstore(0xc80, mload(0xd20))
        }
        default {
            mstore(0xd40, add(add(mul(mload(0xc20), mload(0xd20)), mul(mload(0xc40), mload(0xd00))), add(mul(mload(0xc60), mload(0xce0)), mul(mload(0xc80), mload(0xcc0)))))
            mstore(0xd60, add(add(mul(mload(0xc40), mload(0xd20)), mul(mload(0xc60), mload(0xd00))), mul(mload(0xc80), mload(0xce0))))
            mstore(0xd80, add(mul(mload(0xc60), mload(0xd20)), mul(mload(0xc80), mload(0xd00))))
            mstore(0xda0, mul(mload(0xc80), mload(0xd20)))
            let d0 := mod(sub(add(add(OFF5, mul(mload(0xc00), mload(0xca0))), mload(0xd40)), mload(0xda0)), P)
            let d1 := mod(add(add(mul(mload(0xc00), mload(0xcc0)), mul(mload(0xc20), mload(0xca0))), mload(0xd60)), P)
            let d2 := mod(add(sub(add(OFF5, add(add(mul(mload(0xc00), mload(0xce0)), mul(mload(0xc20), mload(0xcc0))), mul(mload(0xc40), mload(0xca0)))), mload(0xd40)), add(mload(0xd80), mload(0xda0))), P)
            let d3 := mod(add(sub(add(OFF5, add(add(mul(mload(0xc00), mload(0xd00)), mul(mload(0xc20), mload(0xce0))), add(mul(mload(0xc40), mload(0xcc0)), mul(mload(0xc60), mload(0xca0))))), mload(0xd60)), mload(0xda0)), P)
            let d4 := mod(sub(add(OFF5, add(add(add(mul(mload(0xc00), mload(0xd20)), mul(mload(0xc20), mload(0xd00))), add(mul(mload(0xc40), mload(0xce0)), mul(mload(0xc60), mload(0xcc0)))), mul(mload(0xc80), mload(0xca0)))), mload(0xd80)), P)
            mstore(0xc00, d0)
            mstore(0xc20, d1)
            mstore(0xc40, d2)
            mstore(0xc60, d3)
            mstore(0xc80, d4)
        }
        if lt(add(i, 1), 10) { zp := mulmod(zp, zp, P) }
    }
    ac := or(mload(0xc00), or(shl(32, mload(0xc20)), or(shl(64, mload(0xc40)), or(shl(96, mload(0xc60)), shl(128, mload(0xc80))))))
}

            function evalFinalPolyBase(coeffsMem, count, zBase) -> acc {
                let idx := sub(count, 1)
                acc := mload(add(coeffsMem, shl(5, idx)))
                let z := mod(zBase, P)
                for {} gt(idx, 0) {} {
                    idx := sub(idx, 1)
                    acc := fp5Add(fp5Scale(acc, z), mload(add(coeffsMem, shl(5, idx))))
                }
            }

            function fail(code) {
                mstore(0x00, shl(224, code))
                revert(0x00, 4)
            }

            // ====== Profile Setup ======
            switch profileId
            case 0 {
                // M1_TOY: mu0=12, finalVars=0, pow=16, q=[4,3,2]
                mstore(0xa40, 12)
                mstore(0xa60, 0)
                mstore(0xa80, 240)
                mstore(0xaa0, 4)
                mstore(0xac0, 3)
                mstore(0xae0, 2)
            }
            case 1 {
                // MCA_128-R1 (hotspot 2): mu0=18, finalVars=6, pow=30, q=[25,21,17],
                // domains (22,19,16). pr-15 query minima at grinding 30; the pinned
                // soundness model gives 128.13 MCA bits (see soundness check 5 Dec).
                // NOTE: no prover ships in this repo, so no proof exists yet for
                // this profile; end-to-end revm verification awaits a regenerated
                // proof. Gas below is analytic (measured per-query costs).
                mstore(0xa40, 18)
                mstore(0xa60, 6)
                mstore(0xa80, 226)
                mstore(0xaa0, 25)
                mstore(0xac0, 21)
                mstore(0xae0, 17)
            }
            default {
                // JOHNSON_128 (profileId == 2): mu0=18, finalVars=6, pow=22, q=[56,45,37]
                mstore(0xa40, 18)
                mstore(0xa60, 6)
                mstore(0xa80, 234)
                mstore(0xaa0, 56)
                mstore(0xac0, 45)
                mstore(0xae0, 37)
            }

            // ====== Main Verification Entry ======
            let cdPtr := whirProof.offset
            mstore(0x7e0, add(cdPtr, whirProof.length)) // cdEnd

            // 1. Public boundaries yPub0, yPub1
            mstore(0x80, 0x383238382d707562300000000000000000000000000000000000000000000000)
            mstore(add(0x80, 9), depsHash)
            mstore(add(0x80, 41), shl(224, claimCount))
            mstore(0x8c0, sampleFp5(keccak256(0x80, 45))) // yPub0

            mstore8(add(0x80, 8), 0x31)
            mstore(0x8e0, sampleFp5(keccak256(0x80, 45))) // yPub1

            // 2. Init Transcript ("leanPCS-WHIR-KoalaBear5-v2" || uint8(profileId) || depsHash || uint32BE(claimCount))
            mstore(0x80, 0x6c65616e5043532d574849522d4b6f616c6142656172352d7632000000000000)
            mstore8(add(0x80, 26), profileId)
            mstore(add(0x80, 27), depsHash)
            mstore(add(0x80, 59), shl(224, claimCount))
            {
                let st := keccak256(0x80, 63)
                let gPub
                gPub, st := squeezeFp5(st)
                mstore(0x7c0, gPub)

                // 3. Read root_0 + OOD_0
                if gt(add(cdPtr, 32), mload(0x7e0)) { fail(0x82880001) }
                let root0 := calldataload(cdPtr)
                cdPtr := add(cdPtr, 32)
                mstore(0x820, root0)
                mstore(0x00, st)
                mstore(0x20, root0)
                st := keccak256(0x00, 64)

                let zOod0
                zOod0, st := squeezeFp5(st)
                mstore(0x6c0, zOod0)

                let gamma0
                gamma0, st := squeezeFp5(st)
                mstore(0x740, gamma0)

                let yOod0, p1, g0 := readFp5(cdPtr, mload(0x7e0))
                if iszero(g0) { fail(0x82880002) }
                cdPtr := p1
                mstore(0x00, st)
                mstore(0x20, shl(96, yOod0))
                st := keccak256(0x00, 52)
                mstore(0x860, st)

                let clm := fp5Add(
                    fp5Add(mload(0x8c0), fp5Mul(gPub, mload(0x8e0))),
                    fp5Mul(gamma0, yOod0)
                )
                mstore(0x840, clm)
            }

            // 4. Three folding rounds (r = 0, 1, 2)
            for { let r := 0 } lt(r, 3) { r := add(r, 1) } {
                let alphaBase := add(0x440, shl(7, r)) // r * 4 * 32
                for { let s := 0 } lt(s, 4) { s := add(s, 1) } {
                    let cdEnd := mload(0x7e0)
                    let c0, pc0, ok0 := readFp5(cdPtr, cdEnd)
                    if iszero(ok0) { fail(0x82880003) }
                    let c1, pc1, ok1 := readFp5(pc0, cdEnd)
                    if iszero(ok1) { fail(0x82880004) }
                    let c2, pc2, ok2 := readFp5(pc1, cdEnd)
                    if iszero(ok2) { fail(0x82880005) }
                    cdPtr := pc2

                    let lhs := fp5Add(fp5Add(c0, c0), fp5Add(c1, c2))
                    if iszero(eq(lhs, mload(0x840))) { fail(0x82880006) }

                    let st := mload(0x860)
                    mstore(0x80, st)
                    mstore(add(0x80, 32), shl(96, c0))
                    mstore(add(0x80, 52), shl(96, c1))
                    mstore(add(0x80, 72), shl(96, c2))
                    st := keccak256(0x80, 92)

                    let alpha
                    alpha, st := squeezeFp5(st)
                    mstore(0x860, st)
                    mstore(add(alphaBase, shl(5, s)), alpha)
                    mstore(0x840, fp5Add(c0, fp5Mul(alpha, fp5Add(c1, fp5Mul(alpha, c2)))))
                }

                if lt(r, 2) {
                    let cdEnd := mload(0x7e0)
                    if gt(add(cdPtr, 32), cdEnd) { fail(0x82880007) }
                    let nxtRoot := calldataload(cdPtr)
                    cdPtr := add(cdPtr, 32)
                    mstore(0x8a0, nxtRoot)

                    let st := mload(0x860)
                    mstore(0x00, st)
                    mstore(0x20, nxtRoot)
                    st := keccak256(0x00, 64)

                    let zOodNext
                    zOodNext, st := squeezeFp5(st)
                    mstore(add(0x6c0, shl(5, add(r, 1))), zOodNext)

                    let yOodNext, pn, okn := readFp5(cdPtr, cdEnd)
                    if iszero(okn) { fail(0x82880008) }
                    cdPtr := pn
                    mstore(0x880, yOodNext)
                    mstore(0x00, st)
                    mstore(0x20, shl(96, yOodNext))
                    mstore(0x860, keccak256(0x00, 52))
                }
                if eq(r, 2) {
                    let numFinal := shl(mload(0xa60), 1) // 1 or 64
                    let byteLen := mul(numFinal, 20)
                    let cdEnd := mload(0x7e0)
                    if gt(add(cdPtr, byteLen), cdEnd) { fail(0x82880009) }
                    mstore(0x5e00, mload(0x860))
                    calldatacopy(0x5e20, cdPtr, byteLen)
                    mstore(0x860, keccak256(0x5e00, add(32, byteLen)))
                    for { let i := 0 } lt(i, numFinal) { i := add(i, 1) } {
                        let w := shr(96, mload(add(0x5e20, mul(i, 20))))
                        if or(and(w, SIGN5), and(add(w, BIAS5), SIGN5)) { fail(0x82880009) }
                        mstore(add(0x5600, shl(5, i)), w)
                    }
                    cdPtr := add(cdPtr, byteLen)
                }

                // PoW check
                {
                    if gt(add(cdPtr, 8), mload(0x7e0)) { fail(0x8288000a) }
                    let powWord := calldataload(cdPtr)
                    cdPtr := add(cdPtr, 8)
                    mstore(0x00, mload(0x860))
                    mstore(0x20, powWord)
                    let st := keccak256(0x00, 40)
                    if shr(mload(0xa80), st) { fail(0x8288000b) }
                    mstore(0x860, st)
                }

                // Round parameters
                let numQ := mload(add(0xaa0, shl(5, r)))
                let omega := OMEGA_15
                let depth := 11
                switch profileId
                case 0 {
                    if eq(r, 1) { omega := OMEGA_11 depth := 7 }
                    if eq(r, 2) { omega := OMEGA_7 depth := 3 }
                }
                case 1 {
                    // Hotspot (2) rate schedule (22,19,16): same roots/depths as Johnson.
                    if eq(r, 0) { omega := OMEGA_22 depth := 18 }
                    if eq(r, 1) { omega := OMEGA_19 depth := 15 }
                    if eq(r, 2) { omega := OMEGA_16 depth := 12 }
                }
                default {
                    if eq(r, 0) { omega := OMEGA_22 depth := 18 }
                    if eq(r, 1) { omega := OMEGA_19 depth := 15 }
                    if eq(r, 2) { omega := OMEGA_16 depth := 12 }
                }
                let cosetMask := sub(shl(depth, 1), 1)

                mstore(0x860, squeezeIndices(mload(0x860), numQ, cosetMask))

                // Hotspot (3): precompute xBase = OMEGA^bitRev(qIdx) for the round
                // and batch-invert once, instead of fpInvP(fpPow(...)) per query.
                // xBase[0..numQ-1] at 0x6400, invX[0..numQ-1] at 0x6c00.
                for { let q := 0 } lt(q, numQ) { q := add(q, 1) } {
                    let qIdx := mload(add(0x1000, shl(5, q)))
                    mstore(add(0x6400, shl(5, q)), fpPow(omega, bitRev(qIdx, depth)))
                }
                batchInvert(0x6400, 0x6c00, numQ)

                // Read leaves, hash leaves, fold cosets
                for { let q := 0 } lt(q, numQ) { q := add(q, 1) } {
                    let qIdx := mload(add(0x1000, shl(5, q)))
                    let cdEnd := mload(0x7e0)
                    if gt(add(cdPtr, 320), cdEnd) { fail(0x8288000c) }
                    calldatacopy(0x100, cdPtr, 320)
                    let leafHash := keccak256(0x100, 320)
                    mstore(add(0x3800, shl(5, q)), qIdx)
                    mstore(add(0x4200, shl(5, q)), leafHash)

                    for { let m := 0 } lt(m, 16) { m := add(m, 1) } {
                        let w := shr(96, mload(add(0x100, mul(m, 20))))
                        if or(and(w, SIGN5), and(add(w, BIAS5), SIGN5)) { fail(0x8288000d) }
                        mstore(add(0x240, shl(5, m)), w)
                    }
                    cdPtr := add(cdPtr, 320)
                    let fv, npt := foldCoset4(mload(add(0x6400, shl(5, q))), mload(add(0x6c00, shl(5, q))), alphaBase)
                    mstore(add(0x4c00, shl(5, q)), fv)
                    if eq(r, 0) { mstore(add(0x1a00, shl(5, q)), npt) }
                    if eq(r, 1) { mstore(add(0x2400, shl(5, q)), npt) }
                    if eq(r, 2) { mstore(add(0x2e00, shl(5, q)), npt) }
                }

                let pNext, okMp := verifyMultiproof(mload(0x820), depth, numQ, cdPtr, mload(0x7e0))
                if iszero(okMp) { fail(0x8288000e) }
                cdPtr := pNext

                if lt(r, 2) {
                    let gammaNext
                    let st := mload(0x860)
                    gammaNext, st := squeezeFp5(st)
                    mstore(0x860, st)
                    mstore(add(0x740, shl(5, add(r, 1))), gammaNext)
                    let clm := fp5Add(mload(0x840), fp5Mul(gammaNext, mload(0x880)))
                    let gPow := fp5Mul(gammaNext, gammaNext)
                    for { let q := 0 } lt(q, numQ) { q := add(q, 1) } {
                        clm := fp5Add(clm, fp5Mul(gPow, mload(add(0x4c00, shl(5, q)))))
                        gPow := fp5Mul(gPow, gammaNext)
                    }
                    mstore(0x840, clm)
                    mstore(0x820, mload(0x8a0))
                }
                if eq(r, 2) {
                    let fVars := mload(0xa60)
                    switch fVars
                    case 0 {
                        let cf := mload(0x5600)
                        for { let q := 0 } lt(q, numQ) { q := add(q, 1) } {
                            if iszero(eq(mload(add(0x4c00, shl(5, q))), cf)) { fail(0x8288000f) }
                        }
                    }
                    default {
                        let numFinal := shl(fVars, 1)
                        for { let q := 0 } lt(q, numQ) { q := add(q, 1) } {
                            let expected := evalFinalPolyBase(0x5600, numFinal, mload(add(0x2e00, shl(5, q))))
                            if iszero(eq(mload(add(0x4c00, shl(5, q))), expected)) { fail(0x8288000f) }
                        }
                    }
                }
            }

            // 5. Final sumcheck steps if finalVars > 0
            let fVars := mload(0xa60)
            if gt(fVars, 0) {
                let alphaFinalBase := add(0x440, 384) // 12 * 32
                for { let s := 0 } lt(s, fVars) { s := add(s, 1) } {
                    let cdEnd := mload(0x7e0)
                    let c0, pc0, ok0 := readFp5(cdPtr, cdEnd)
                    if iszero(ok0) { fail(0x82880011) }
                    let c1, pc1, ok1 := readFp5(pc0, cdEnd)
                    if iszero(ok1) { fail(0x82880012) }
                    let c2, pc2, ok2 := readFp5(pc1, cdEnd)
                    if iszero(ok2) { fail(0x82880013) }
                    cdPtr := pc2

                    let lhs := fp5Add(fp5Add(c0, c0), fp5Add(c1, c2))
                    if iszero(eq(lhs, mload(0x840))) { fail(0x82880014) }

                    let st := mload(0x860)
                    mstore(0x80, st)
                    mstore(add(0x80, 32), shl(96, c0))
                    mstore(add(0x80, 52), shl(96, c1))
                    mstore(add(0x80, 72), shl(96, c2))
                    st := keccak256(0x80, 92)

                    let alpha
                    alpha, st := squeezeFp5(st)
                    mstore(0x860, st)
                    mstore(add(alphaFinalBase, shl(5, s)), alpha)
                    mstore(0x840, fp5Add(c0, fp5Mul(alpha, fp5Add(c1, fp5Mul(alpha, c2)))))
                }

                // Fold finalCoeffs in-place at alpha[12..17]
                let half := shl(fVars, 1)
                for { let s := 0 } lt(s, fVars) { s := add(s, 1) } {
                    half := shr(1, half)
                    let a := mload(add(alphaFinalBase, shl(5, s)))
                    for { let m := 0 } lt(m, half) { m := add(m, 1) } {
                        let f0 := mload(add(0x5600, shl(6, m)))
                        let f1 := mload(add(0x5600, add(shl(6, m), 32)))
                        mstore(add(0x5600, shl(5, m)), fp5Add(f0, fp5Mul(a, fp5Sub(f1, f0))))
                    }
                }
            }
            mstore(0x800, mload(0x5600)) // cFinal

            if iszero(eq(cdPtr, mload(0x7e0))) { fail(0x82880010) }

            // 6. Final W_total(allAlphas)
            let mu := mload(0xa40)
            let wTotal := fp5Add(1, fp5Mul(mload(0x440), fp5Sub(mload(0x7c0), 1)))
            for { let i := 1 } lt(i, mu) { i := add(i, 1) } {
                wTotal := fp5Mul(wTotal, fp5Sub(1, mload(add(0x440, shl(5, i)))))
            }

            // OOD0
            wTotal := fp5Add(wTotal, fp5Mul(mload(0x740), evalPowKernel(0x440, mu, mload(0x6c0))))

            // Round 0->1 OOD1 + q0 shifts
            let mu1 := sub(mu, 4)
            let q0 := mload(0xaa0)
            let g1 := mload(0x760)
            wTotal := fp5Add(wTotal, fp5Mul(g1, evalPowKernel(0x4c0, mu1, mload(0x6e0))))
            let gp1 := fp5Mul(g1, g1)
            for { let q := 0 } lt(q, q0) { q := add(q, 1) } {
                let k
                switch mu1
                case 14 { k := evalPowKernelBaseV5_14(0x4c0, mload(add(0x1a00, shl(5, q)))) }
                case 10 { k := evalPowKernelBaseV5_10(0x4c0, mload(add(0x1a00, shl(5, q)))) }
                default { k := evalPowKernelBase(0x4c0, mu1, mload(add(0x1a00, shl(5, q)))) }
                wTotal := fp5Add(wTotal, fp5Mul(gp1, k))
                gp1 := fp5Mul(gp1, g1)
            }

            // Round 1->2 OOD2 + q1 shifts
            let mu2 := sub(mu, 8)
            let q1 := mload(0xac0)
            let g2 := mload(0x780)
            wTotal := fp5Add(wTotal, fp5Mul(g2, evalPowKernel(0x540, mu2, mload(0x700))))
            let gp2 := fp5Mul(g2, g2)
            for { let q := 0 } lt(q, q1) { q := add(q, 1) } {
                let k
                switch mu2
                case 14 { k := evalPowKernelBaseV5_14(0x540, mload(add(0x2400, shl(5, q)))) }
                case 10 { k := evalPowKernelBaseV5_10(0x540, mload(add(0x2400, shl(5, q)))) }
                default { k := evalPowKernelBase(0x540, mu2, mload(add(0x2400, shl(5, q)))) }
                wTotal := fp5Add(wTotal, fp5Mul(gp2, k))
                gp2 := fp5Mul(gp2, g2)
            }

            ok := eq(mload(0x840), fp5Mul(mload(0x800), wTotal))
        }
    }
}
