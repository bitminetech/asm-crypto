import Proofs.BlsG2Add.ARMDoubleCall
import Proofs.BlsG2Add.ARMStart
import Proofs.BlsG2Add.Representation

set_option autoImplicit false

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells)

theorem stages_keep_masks {b : Word} {original s out : State} {sites : List (Stage × Nat)}
    {events : List InstructionObservation}
    (walk : StagesReplay b original sites s events out) :
    out.readReg64 .x22 = s.readReg64 .x22 ∧ out.readReg64 .x23 = s.readReg64 .x23 := by
  induction walk with
  | nil => exact ⟨rfl,rfl⟩
  | @cons stage offset tail s out head rest loc enough step later ih =>
    obtain ⟨keptX,keptY⟩ := ih
    have frame := Crypto.AES128CTR.ARM64.decoded_register_frame protectedRegister
      (arguments stage) s (by
        rcases stage with ⟨op,i,lhs,rhs⟩
        by_cases unary : (Stage.mk op i lhs rhs).callee = .square <;>
          cases lhs <;> cases rhs <;> simp only [arguments,if_pos,if_neg,unary,List.append_nil,List.append_cons] <;> rfl)
    exact ⟨keptX.trans ((step.frame.regs 22#5 (by decide)).trans (frame.regs 22#5 (by decide))),
      keptY.trans ((step.frame.regs 23#5 (by decide)).trans (frame.regs 23#5 (by decide)))⟩

theorem plan_outside_stack {base : Word} (c : Invocation base) {stages : List Stage}
    {s t : Arm64.Memory} (path : PlanExecution (layout c.cpu) stages s t)
    (p : Word) (away : ¬(stackRegion c.cpu).Contains p) : t.cells p = s.cells p :=
  path.outside (layout_valid c) p (fun h => away (spill_inside c p h)) (fun h => away (work_inside c p h))

theorem plan_keeps_save {base : Word} (c : Invocation base) {stages : List Stage}
    {s t : Arm64.Memory} (path : PlanExecution (layout c.cpu) stages s t)
    (p : Word) (inSave : (savedRegion c.cpu).Contains p) : t.cells p = s.cells p := by
  apply path.outside (layout_valid c)
  · rw [spill_slice]
    rw [saved_slice] at inSave
    exact fun h => slices_disjoint _ 1056 384 2496 96 c.stackValid
      (by decide) (by change _ ≤ 2592; decide) (by decide) (by decide) p ⟨h,inSave⟩
  · rw [work_slice]
    rw [saved_slice] at inSave
    exact fun h => slices_disjoint _ 1440 1056 2496 96 c.stackValid
      (by decide) (by change _ ≤ 2592; decide) (by decide) (by decide) p ⟨h,inSave⟩

theorem double_outside_stack {base : Word} (c : Invocation base) {s t : State}
    (start : AtDouble base c.cpu s) (out : Doubled c s t)
    (p : Word) (away : ¬(stackRegion c.cpu).Contains p) : t.mem.cells p = s.mem.cells p := by
  apply out.frame p
  · rw [double_stack start]
    exact fun h => away (Crypto.BlsFp12Conjugate.slice_inside _ 576 864 c.stackValid
      (by change _ ≤ 2592; decide) (by decide) p h)
  · rw [double_region_slice]
    exact fun h => away (Crypto.BlsFp12Conjugate.slice_inside _ 1440 288 c.stackValid
      (by change _ ≤ 2592; decide) (by decide) p h)

theorem double_keeps_tail {base : Word} (c : Invocation base) {s t : State}
    (start : AtDouble base c.cpu s) (out : Doubled c s t)
    (off count : Nat) (over : 1728 ≤ off) (fits : off+count ≤ 2592) (someBytes : 0 < count)
    (p : Word) (inside : (Crypto.BlsFp12Conjugate.slice (stackRegion c.cpu) off count).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply out.frame p
  · rw [double_stack start]
    exact fun h => slices_disjoint _ 576 864 off count c.stackValid
      (by omega) fits (by decide) someBytes p ⟨h,inside⟩
  · rw [double_region_slice]
    exact fun h => slices_disjoint _ 1440 288 off count c.stackValid
      over fits (by decide) someBytes p ⟨h,inside⟩

theorem source_point_same {base : Word} (c : Invocation base) {m n : Arm64.Memory} (side : Bool)
    (same : ∀ p, ¬(stackRegion c.cpu).Contains p → m.cells p = n.cells p) :
    readPoint m (source (layout c.cpu) side) = readPoint n (source (layout c.cpu) side) := by
  have lane (i : Fin 3) : BlsFp6Neg.readFp2 m (inputSlot (layout c.cpu) side i).base =
      BlsFp6Neg.readFp2 n (inputSlot (layout c.cpu) side i).base := by
    apply fp2_bytes_agree _ _ (inputSlot_valid (layout_valid c) side i)
    intro p hit
    exact same p (fun stack => c.stackSource side p ⟨stack,inputSlot_inside (layout_valid c) side i p hit⟩)
  have h0 := congrArg Crypto.BlsFp2Add.Coefficients.bytes (lane 0)
  have h1 := congrArg Crypto.BlsFp2Add.Coefficients.bytes (lane 1)
  have h2 := congrArg Crypto.BlsFp2Add.Coefficients.bytes (lane 2)
  change (BlsFp6Neg.readFp2 m (source (layout c.cpu) side+0#64)).bytes =
    (BlsFp6Neg.readFp2 n (source (layout c.cpu) side+0#64)).bytes at h0
  change (BlsFp6Neg.readFp2 m (source (layout c.cpu) side+96#64)).bytes =
    (BlsFp6Neg.readFp2 n (source (layout c.cpu) side+96#64)).bytes at h1
  change (BlsFp6Neg.readFp2 m (source (layout c.cpu) side+192#64)).bytes =
    (BlsFp6Neg.readFp2 n (source (layout c.cpu) side+192#64)).bytes at h2
  rw [BitVec.add_zero] at h0
  unfold readPoint
  rw [h0,h1,h2]

end Crypto.BlsG2Add.ARM64
