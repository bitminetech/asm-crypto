import Proofs.Ed25519PublicKey.RISCV64ReboundPointOperands
import Proofs.Ed25519PublicKey.RISCV64ReboundBasePoint

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (reservedStack savedBase)
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey (CallerGeometry basePoint linkedBasePoint pruneScalar PointWords scalarMul)
open Crypto.Reference.SHA512Block (hashSeed)

private theorem addressOffset (base : Addr) (n k : Nat)
    (small : n + k < 2 ^ 64) :
    (base + BitVec.ofNat 64 n + BitVec.ofNat 64 k - base).toNat = n + k := by
  rw [BitVec.add_assoc, BitVec.add_comm base, BitVec.add_sub_cancel, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem scalarEntryDistance {s expanded : CPU} {seed : Vector UInt8 32}
    (dispatch : ReboundPointView s expanded seed) (j : Fin 32) :
    let call := reboundPointEntry expanded
    let addr := call.reg 11#5 + BitVec.ofNat 64 j.val
    128 ≤ (addr - reservedStack call 384).toNat ∧
      128 ≤ (addr - (reservedStack call 384 + 256#64)).toNat ∧ 104 ≤ (addr - savedBase call).toNat := by
  let call := reboundPointEntry expanded
  let floor := s.reg 2#5 - 1664#64
  have source : call.reg 11#5 = floor + 1360#64 := dispatch.scalar.trans (by
    simp only [floor, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)
  have frame : reservedStack call 384 = floor + 864#64 := dispatch.frame
  have saved : savedBase call = floor + 1248#64 := by
    rw [savedBase, show call.reg 2#5 = _ from dispatch.stack]
    simp only [floor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have first : call.reg 11#5 = reservedStack call 384 + BitVec.ofNat 64 496 := by
    rw [source, frame, BitVec.add_assoc]
    rfl
  have second : call.reg 11#5 = (reservedStack call 384 + 256#64) + BitVec.ofNat 64 240 := by
    rw [source, frame, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have third : call.reg 11#5 = savedBase call + BitVec.ofNat 64 112 := by
    rw [source, saved, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [first, addressOffset _ _ _ (by have := j.isLt; omega)]; omega
  · rw [second, addressOffset _ _ _ (by have := j.isLt; omega)]; omega
  · rw [third, addressOffset _ _ _ (by have := j.isLt; omega)]; omega

attribute [local irreducible] pointMulEntry mulLoop reboundPointEntry

private theorem preservedRoundCell {arm : CPU} (geom : PointMulIterationGeometry arm)
    (base : Addr) (stack : arm.reg 2#5 = base) (off : Nat) (lo : 256 ≤ off) (hi : off ≤ 1024) :
    PointMulRoundOutside arm (base + BitVec.ofNat 64 off) := by
  have native := pointMulRound_protectsAbove arm geom off lo hi
  exact (congrArg (fun p => PointMulRoundOutside arm (p + BitVec.ofNat 64 off)) stack) ▸ native

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def reboundPoint_operands {s expanded : CPU} {scope : BorrowScope} {seed : Vector UInt8 32}
    (dispatch : ReboundPointView s expanded seed)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (path : BorrowedPhase scope.protected s (reboundPointEntry expanded))
    (ro : ∀ j : Fin 128, ((s.mem.perm (s.pc + 6448#64 + BitVec.ofNat 64 j.val)).w &&
      !(s.mem.perm (s.pc + 6448#64 + BitVec.ofNat 64 j.val)).x) = false)
    (literal : pointAt s (s.pc + 6448#64) = linkedBasePoint)
    (rounds : ∀ i < 256, PointMulIterationGeometry (mulLoop (pointMulEntry (reboundPointEntry expanded)) i)) :
    ReboundMulInputs (reboundPointEntry expanded) seed := by
  let call := reboundPointEntry expanded
  let start := pointMulEntry call
  let snapshot := reboundPoint_snapshot dispatch geometry
  have entered := pointMulEntry_initial call snapshot
  have scalar : call.reg 11#5 = start.reg 2#5 + BitVec.ofNat 64 496 := by
    rw [show call.reg 11#5 = _ from dispatch.scalar, show start.reg 2#5 = _ from entered.stack,
      show reservedStack call 384 = _ from dispatch.frame]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stack (i : Nat) (first : i < 256) : (mulLoop start i).reg 2#5 = start.reg 2#5 :=
    mulLoop_stack start i (fun j fit => rounds j (by omega))
  have base : (pointAt (mulEntryPointers call) ((mulEntryPointers call).reg 12#5)).point = basePoint :=
    @reboundPoint_basePoint s expanded seed scope.protected path dispatch geometry ro literal
  have bytes (j : Fin 32) : call.mem.read8 (call.reg 11#5 + BitVec.ofNat 64 j.val) =
      scalarByte (pruneScalar (hashSeed seed)) j.val :=
    (dispatch.bytes j).trans (scalarByte_pruned (hashSeed seed) j)
  refine ReboundMulInputs.mk snapshot rounds base bytes (scalarEntryDistance dispatch) ?_ ?_
  · intro i fit j
    have whole := preservedRoundCell (rounds i fit) _ (stack i fit) (256 + j.val)
      (by omega) (by have := j.isLt; omega)
    have address : start.reg 2#5 + BitVec.ofNat 64 (256 + j.val) =
        start.reg 2#5 + 256#64 + BitVec.ofNat 64 j.val := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    exact (congrArg (PointMulRoundOutside (mulLoop start i)) address) ▸ whole
  · intro i fit j
    have whole := preservedRoundCell (rounds i fit) _ (stack i fit) (496 + j.val)
      (by omega) (by have := j.isLt; omega)
    have address : start.reg 2#5 + BitVec.ofNat 64 (496 + j.val) =
        call.reg 11#5 + BitVec.ofNat 64 j.val := by
      rw [scalar, BitVec.ofNat_add, BitVec.add_assoc]
    exact (congrArg (PointMulRoundOutside (mulLoop start i)) address) ▸ whole

end Crypto.Ed25519.PublicKey.RISCV64
