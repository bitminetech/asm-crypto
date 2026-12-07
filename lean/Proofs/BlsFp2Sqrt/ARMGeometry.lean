import Proofs.BlsFp2Sqrt.ARMContext

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFpNeg.ARM64 (readWords)

def coefficient (s : State) (lane : Fin 2) : Region :=
  regionSlice (inputArea s) (48 * lane.val) 48

def operandArea (base : Address) (s : State) : Pointer → Region
  | .input lane => coefficient s lane
  | .work lane => slot s lane
  | .sqrtExponent => exponentArea base

theorem operand_address (base : Address) (s : State) (op : Pointer) :
    (operandArea base s op).base = op.address base s := by cases op <;> rfl

theorem coefficient_inside {base : Address} (c : Invocation base) (lane : Fin 2)
    {p : Address} (member : (coefficient c.cpu lane).Contains p) :
    (inputArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.inputValid (by change 48 * lane.val + 48 ≤ 96; omega) p member

theorem operand_valid {base : Address} (c : Invocation base) (op : Pointer) :
    (operandArea base c.cpu op).Valid := by
  cases op with
  | input lane =>
    exact regionSlice_valid _ _ _ c.inputValid (by change 48 * lane.val + 48 ≤ 96; omega)
  | work lane => exact slot_valid c lane
  | sqrtExponent => exact c.constantsValid.1

theorem operand_read {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (op : Pointer)
    (p : Address) (member : (operandArea base c.cpu op).Contains p) :
    s.mem.canRead p 1 = true := by
  apply ctx.read
  cases op with
  | input lane => exact c.readInput p (coefficient_inside c lane member)
  | work lane => exact c.readStack p (slot_inside c lane p member)
  | sqrtExponent => exact c.readConstants p (.inl member)

theorem work_write {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (lane : Fin 4)
    (p : Address) (member : (slot c.cpu lane).Contains p) :
    s.mem.canWrite p 1 = true :=
  ctx.write p (c.writeStack p (slot_inside c lane p member))

theorem slots_disjoint {base : Address} (c : Invocation base) {i j : Fin 4} (distinct : i ≠ j) :
    (slot c.cpu i).Disjoint (slot c.cpu j) := by
  have different : i.val ≠ j.val := fun equal => distinct (Fin.eq_of_val_eq equal)
  by_cases ordered : i.val < j.val
  · exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1040 + 48 * i.val + 48 ≤ 1040 + 48 * j.val; omega)
      (by change 1040 + 48 * j.val + 48 ≤ 1328; omega)
  · intro p ⟨insideI, insideJ⟩
    exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1040 + 48 * j.val + 48 ≤ 1040 + 48 * i.val; omega)
      (by change 1040 + 48 * i.val + 48 ≤ 1328; omega) p ⟨insideJ, insideI⟩

theorem child_slot_disjoint {base : Address} (c : Invocation base) (i : Fin 4) :
    (childArea c.cpu).Disjoint (slot c.cpu i) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by change 0 + 1040 ≤ 1040 + 48 * i.val; omega)
    (by change 1040 + 48 * i.val + 48 ≤ 1328; omega)

theorem child_saved_disjoint {base : Address} (c : Invocation base) :
    (childArea c.cpu).Disjoint (savedArea c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1232 + 96 ≤ 1328; decide)

theorem slot_saved_disjoint {base : Address} (c : Invocation base) (i : Fin 4) :
    (slot c.cpu i).Disjoint (savedArea c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by change 1040 + 48 * i.val + 48 ≤ 1232; omega) (by change 1232 + 96 ≤ 1328; decide)

theorem work_input_disjoint {base : Address} (c : Invocation base) (slotId : Fin 4) (lane : Fin 2) :
    (slot c.cpu slotId).Disjoint (coefficient c.cpu lane) :=
  fun p ⟨work, input⟩ => c.stackInput p ⟨slot_inside c slotId p work, coefficient_inside c lane input⟩

theorem work_aligned {base : Address} (c : Invocation base) {s : State} (h : Pointers base c.cpu s) :
    s.spAligned = true := by
  rw [State.spAligned, h.work, work_base,
    Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 288#64 (eq_of_beq c.alignedSP) (by decide)]
  decide

end Crypto.BlsFp2Sqrt.ARM64
