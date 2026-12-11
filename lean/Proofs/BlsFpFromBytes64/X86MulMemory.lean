import Proofs.BlsFpFromBytes64.X86MultiplyPath

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree FieldWrite)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64.StandardCall (readLimbs pushed_byte savedBase)
open Crypto.HMACSHA256 (regionSlice_subset)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

theorem call_preserves {base : Val} (c : Invocation profile base) {t u : Cpu} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u)
    (p : Val) (past : ¬(nestedLink c.cpu).Contains p) :
    (byteView u.mem).cells p = (byteView t.mem).cells p := by
  rw [call.mem, bitLink, byteView_write64]
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _ (link_region_valid c) p past)
where
  bitLink : t.regs.get .rsp - 8#64 = (nestedLink c.cpu).base := by
    rw [fixed.stack, nested_base, BitVec.sub_sub]
    rfl

theorem link_inside_child {base : Val} (c : Invocation profile base) (p : Val) :
    (nestedLink c.cpu).Contains p → (childFrame c.cpu).Contains p :=
  regionSlice_subset _ 56 8 0 64 c.stackValid (by decide) (by decide) (by change _ ≤ 264; decide) p

theorem backing_preserves {base : Val} (c : Invocation profile base) {t u : Cpu} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u)
    (p : Val) (outside : ¬(childFrame c.cpu).Contains p) :
    (byteView (childPushed u).mem).cells p = (byteView t.mem).cells p := by
  have frame := congrArg Region.base (child_stack_exact fixed call)
  change savedBase u = (childFrame c.cpu).base at frame
  have beyond : 64 ≤ (p - savedBase u).toNat := by
    rw [frame]
    exact caller_outside_delta _ (child_frame_valid c) p outside
  exact (pushed_byte u p (Nat.le_trans (by decide : 56 ≤ 64) beyond)).trans
    (call_preserves c fixed call p fun hit => outside (link_inside_child c p hit))

theorem left_call_preserves {base : Val} (c : Invocation profile base) {t u : Cpu} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) :
    readLimbs u.mem (childLeft c.cpu i).base = readLimbs t.mem (childLeft c.cpu i).base := by
  rw [native_readLimbs, native_readLimbs]
  apply read_field_agree
  · simpa only [fieldRegion, ← child_left_size c.cpu i] using child_left_valid c i
  · intro p present
    apply call_preserves c fixed call
    intro inLink
    exact child_frame_left c i p ⟨link_inside_child c p inLink, by
      have area : fieldRegion (childLeft c.cpu i).base = childLeft c.cpu i := by cases i <;> rfl
      rwa [area] at present⟩

theorem multiplication_store {base : Val} (c : Invocation profile base) {t u v : Cpu} {i : Stage} {words : Words}
    (fixed : Pointers c.cpu t) (stage : MultiplyPath c i t u v words) :
    FieldWrite (byteView (childPushed u).mem) (byteView v.mem) (childOutput c.cpu i).base words := by
  rw [stage.native.memory, (child_pointers fixed stage.call).1]
  apply FieldWrite.of_store
  cases i
  · exact child_output_valid c .low
  · exact child_output_valid c .high
  · exact c.outputValid

theorem multiplication_preserves {base : Val} (c : Invocation profile base) {t u v : Cpu} {i : Stage} {words : Words}
    (fixed : Pointers c.cpu t) (stage : MultiplyPath c i t u v words) (p : Val)
    (outsideFrame : ¬(childFrame c.cpu).Contains p) (outsideOut : ¬(childOutput c.cpu i).Contains p) :
    (byteView v.mem).cells p = (byteView t.mem).cells p := by
  have area : fieldRegion (childOutput c.cpu i).base = childOutput c.cpu i := by cases i <;> rfl
  have untouched := (multiplication_store c fixed stage).outside p (by rwa [area])
  exact untouched.trans (backing_preserves c fixed stage.call p outsideFrame)

end Crypto.BlsFpFromBytes64.X86_64
