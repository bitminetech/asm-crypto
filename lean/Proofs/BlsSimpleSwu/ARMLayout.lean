import Proofs.BlsSimpleSwu.ARMChild
import Proofs.BlsSimpleSwu.Layout

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset)
open Crypto.BlsFp6Mul (reduced)

def layout (base : Address) (s : State) : Layout :=
  ⟨(input s).base, (literalArea base .table).base, workingStack s, regionSlice (frame s) 0 1456⟩

variable {base : Address} {s : State}

theorem work_region (base : Address) (s : State) :
    (layout base s).workArea = workArea s := by
  change Region.mk (workingStack s) 880 = _
  rw [← work_base]
  rfl

theorem layout_valid (c : Invocation base) : (layout base c.cpu).Valid := by
  have inside {p : Address} (h : (layout base c.cpu).workArea.Contains p) : (frame c.cpu).Contains p := by
    rw [work_region] at h
    exact local_inside c 1456 880 (by decide) h
  refine ⟨c.inputValid, c.validLiteral .table, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_region]
    exact local_valid c 1456 880 (by decide)
  · exact fun p h => c.separated p (.inr (inside h.1)) (.inl h.2)
  · exact fun p h => c.separated p (.inr (inside h.1)) (.inr (.inr ⟨.table,h.2⟩))
  · exact fun p h => c.separated p (.inr (local_inside c 0 1456 (by decide) h.1)) (.inl h.2)
  · exact fun p h => c.separated p (.inr (local_inside c 0 1456 (by decide) h.1))
      (.inr (.inr ⟨.table,h.2⟩))
  · rw [work_region]
    exact local_disjoint c 0 1456 1456 880 (by decide) (by decide)

theorem child_inside (c : Invocation base) (n : Nat) (bound : n ≤ 1456) {p : Address}
    (h : (childArea c.cpu n).Contains p) : (layout base c.cpu).child.Contains p :=
  regionSlice_subset (frame c.cpu) (1456 - n) n 0 1456 (frame_valid c) (by omega) (by omega)
    (by change 0 + 1456 ≤ 2432; decide) p h

theorem work_member (c : Invocation base) (i : Fin 9) {p : Address}
    (h : ((Operand.work i).region (layout base c.cpu)).Contains p) : (workArea c.cpu).Contains p := by
  rw [← work_region base]
  exact work_inside (layout_valid c) i h

theorem slot_inside (c : Invocation base) (i : Fin 9) {p : Address}
    (h : ((Operand.work i).region (layout base c.cpu)).Contains p) : (frame c.cpu).Contains p :=
  local_inside c 1456 880 (by decide) (work_member c i h)

theorem operand_read (c : Invocation base) (ctx : Context base c.cpu s) (op : Operand) (p : Address)
    (h : (op.region (layout base c.cpu)).Contains p) : s.mem.canRead p 1 = true := by
  apply ctx.read
  cases op with
  | input => exact c.readInput p h
  | coeff i => exact c.readLiteral .table p (coeff_inside (layout_valid c) i h)
  | work i => exact c.readFrame p (slot_inside c i h)

theorem operand_aligned (c : Invocation base) (op : Operand) :
    (op.addr (layout base c.cpu)).toNat % 8 = 0 := by
  cases op with
  | input => exact c.alignedInput
  | work i =>
    apply stack_address_aligned c (BitVec.ofNat 64 (96 * i.val))
    fin_cases i <;> decide
  | coeff i =>
    change ((literalArea base .table).base + BitVec.ofNat 64 (96 * i.val)).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod,
      c.alignedLiteral .table]
    fin_cases i <;> decide

theorem operand_same {a b : State} (same : SamePublic a b) (op : Operand) :
    op.addr (layout base a) = op.addr (layout base b) := by
  cases op with
  | input => exact same.inputAddress
  | coeff => rfl
  | work i => exact congrArg (fun sp => sp - 976#64 + BitVec.ofNat 64 (96 * i.val)) same.stack

theorem parameter_read (c : Invocation base) (ctx : Context base c.cpu s) :
    read (layout base c.cpu) s.mem .input = parameter c.cpu := by
  exact congrArg BlsFp2Add.Coefficients.values (read_pair_same c.inputValid ctx.keepsInput)

#print axioms work_region
#print axioms layout_valid
#print axioms child_inside
#print axioms work_member
#print axioms slot_inside
#print axioms operand_read
#print axioms operand_aligned
#print axioms operand_same
#print axioms parameter_read

end Crypto.BlsSimpleSwu.ARM64
