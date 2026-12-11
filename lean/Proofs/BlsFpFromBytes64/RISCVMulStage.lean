import Proofs.BlsFpFromBytes64.RISCVChildGeometry
import Proofs.BlsFpFromBytes64.RISCVMontgomery

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpMul.RISCV64 (load_limbs_outside readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult Inputs constantRegion poolAddress)
open Crypto.Kzg.FrMul.RISCV64 (savedStack savedMemory read_outside_stack)
open Crypto.HMACSHA256 (regionSlice)

theorem pool_address {base : Addr} {t u : CPU} {i : Stage}
    (call : Entered i base t u) (mul : i.callee = .mul) :
    poolAddress u = (tableRegion base .mulModulus).base := by
  unfold poolAddress
  rw [call.code, mul]
  rfl

theorem child_tables_separated {base : Addr} (c : Invocation base) (table : Table) :
    (childFrame c.cpu).Disjoint (tableRegion base table) := by
  intro p hit
  exact c.stackTable table p ⟨child_frame_inside c p hit.1, hit.2⟩

theorem child_multiply_inputs {base : Addr} (c : Invocation base) {t u : CPU} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) (mul : i.callee = .mul)
    (pool : readLimbs u.mem (tableRegion base .mulModulus).base = Crypto.BlsFpNeg.modulusWords)
    (inverse : u.mem.read64 ((tableRegion base .mulModulus).base + 48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse)
    (right : (readLimbs u.mem (childRight base c.cpu i).base).value < modulus) :
    Inputs u := by
  have stack := child_stack_exact fixed call
  have valid : (Crypto.Kzg.FrMul.RISCV64.stackRegion u).Valid :=
    stack.symm ▸ child_frame_valid c
  have apart : (Crypto.Kzg.FrMul.RISCV64.stackRegion u).Disjoint (tableRegion base .mulModulus) :=
    stack.symm ▸ child_tables_separated c .mulModulus
  have rightApart : (Crypto.Kzg.FrMul.RISCV64.stackRegion u).Disjoint (childRight base c.cpu i) :=
    stack.symm ▸ child_frame_right c i
  have ptr := (child_pointers fixed call).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [pool_address call mul]
    exact (load_limbs_outside u valid _ (c.tableValid .mulModulus) apart (by change 48 ≤ 56; decide)).trans pool
  · rw [pool_address call mul]
    exact (read_outside_stack u valid _ (c.tableValid .mulModulus) apart 48 (by change 56 ≤ 56; decide)).trans inverse
  · rw [ptr, load_limbs_outside u valid _ (child_right_valid c i) rightApart (by cases i <;> change 48 ≤ 48 <;> decide)]
    exact right

theorem child_multiply_value {base : Addr} (c : Invocation base) {t u v : CPU} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) {words : Words}
    (native : SerialResult u v words) :
    words.value = Crypto.BlsFpMul.referenceValue
      (readLimbs u.mem (childLeft c.cpu i).base).value
      (readLimbs u.mem (childRight base c.cpu i).base).value := by
  have stack := child_stack_exact fixed call
  have valid : (Crypto.Kzg.FrMul.RISCV64.stackRegion u).Valid :=
    stack.symm ▸ child_frame_valid c
  have leftApart : (Crypto.Kzg.FrMul.RISCV64.stackRegion u).Disjoint (childLeft c.cpu i) :=
    stack.symm ▸ child_frame_left c i
  have rightApart : (Crypto.Kzg.FrMul.RISCV64.stackRegion u).Disjoint (childRight base c.cpu i) :=
    stack.symm ▸ child_frame_right c i
  obtain ⟨_, left, right⟩ := child_pointers fixed call
  rw [native.refer, left, right,
    load_limbs_outside u valid _ (child_left_valid c i) leftApart (by cases i <;> change 48 ≤ 48 <;> decide),
    load_limbs_outside u valid _ (child_right_valid c i) rightApart (by cases i <;> change 48 ≤ 48 <;> decide)]

end Crypto.BlsFpFromBytes64.RISCV64
