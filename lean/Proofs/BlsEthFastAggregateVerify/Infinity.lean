import Proofs.BlsEthFastAggregateVerify.Answer
import Proofs.BlsG2Uncompress.ARMInfinityBytes
import Proofs.BlsG2Uncompress.RISCVInfinityScan

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

namespace Crypto.BlsEthFastAggregateVerify

open Arm64 (Memory)
open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes tailValue tail_value_eq)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (tailAllZero)
open EthLib.Cryptography.Bls.G2 (infinityBytes)
open EthLib.Cryptography.Bls.Signatures (G2_POINT_AT_INFINITY)

private theorem all_iff (n : Nat) (f : (i : Nat) → i < n → Bool) :
    n.all f = true ↔ ∀ i h, f i h = true := by
  rw [Nat.all_eq_finRange_all,List.all_eq_true]
  constructor
  · intro h i hi
    exact h (⟨i,hi⟩ : Fin n) (List.mem_finRange _)
  · intro h i _
    exact h i.val i.isLt

theorem infinity_iff (sig : BlsG2Uncompress.Input) :
    sig = G2_POINT_AT_INFINITY ↔ sig[0] = 0xc0 ∧ tailAllZero (packBytes sig) 1 = true := by
  have tail : tailAllZero (packBytes sig) 1 = true ↔
      ∀ j : Nat, ∀ hj : j < 95, sig[1+j]'(by omega) = 0 := by
    unfold tailAllZero
    rw [all_iff]
    have sz : (packBytes sig).size - 1 = 95 := by simp [packBytes,ByteArray.size]
    constructor
    · intro ok j hj
      have inside : j < (packBytes sig).size - 1 := by omega
      exact beq_iff_eq.mp (ok j inside)
    · intro ok j hj
      apply beq_iff_eq.mpr
      exact ok j (by omega)
  rw [tail]
  constructor
  · rintro rfl
    exact ⟨by decide,fun j hj => by simp [G2_POINT_AT_INFINITY,infinityBytes,Nat.add_comm 1 j]⟩
  · rintro ⟨first,rest⟩
    apply Vector.ext
    intro i hi
    cases i with
    | zero => exact first
    | succ j =>
      have z := rest j (by omega)
      simpa [G2_POINT_AT_INFINITY,infinityBytes,Nat.add_comm 1 j] using z

theorem signature_iff (m : Memory) (p : Address) :
    readMemoryBytes m p = G2_POINT_AT_INFINITY ↔
      m.read8 p = 0xc0#8 ∧ tailValue m p = 0 := by
  rw [infinity_iff,tail_value_eq]
  apply and_congr_left
  intro _
  simp [readMemoryBytes,← UInt8.toBitVec_inj]

def headDiff (m : Memory) (p : Address) : Address := (m.read8 p).zeroExtend 64 ^^^ 192#64

theorem head_zero (m : Memory) (p : Address) :
    headDiff m p = 0 ↔ m.read8 p = 0xc0#8 := by
  have xor_zero (x y : Address) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff
  rw [headDiff,xor_zero]
  constructor
  · intro e
    have h := congrArg BitVec.toNat e
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] using h
  · intro e
    rw [e]
    decide

theorem arm_zero (m : Memory) (p : Address) :
    (headDiff m p ||| tailValue m p) = 0 ↔ readMemoryBytes m p = G2_POINT_AT_INFINITY := by
  have or_zero (x y : Address) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := BitVec.or_eq_zero_iff
  rw [or_zero,head_zero,signature_iff]

theorem riscv_zero (m : Memory) (p : Address) :
    (BlsG2Uncompress.RISCV64.tailValue m p ||| headDiff m p) = 0 ↔
      readMemoryBytes m p = G2_POINT_AT_INFINITY := by
  have or_zero (x y : Address) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := BitVec.or_eq_zero_iff
  rw [or_zero,head_zero,signature_iff,tail_value_eq,and_comm]
  exact and_congr_right fun _ => BlsG2Uncompress.RISCV64.scanned_infinity_bytes m p

#print axioms infinity_iff
#print axioms signature_iff
#print axioms head_zero
#print axioms arm_zero
#print axioms riscv_zero

end Crypto.BlsEthFastAggregateVerify
