import Proofs.BlsG2Double.ARMTail

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Double.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (stages selectMemory)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted callerLeave leave_caller releaseLocals)
open Crypto.BlsFp12Conjugate (copiedRegion slice slices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word
  writeWords_outside writeWords_canRead restored_register restoreState)

def finished (s : Arm64.State) := runDecoded release (emitted s)

structure ReturnFacts (initial out : Arm64.State) : Prop where
  returns : out.pc = initial.readReg64 .lr
  stack : out.sp = initial.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)

private theorem saved_aligned (sp : Word) (h : sp &&& 15#64 = 0#64) :
    (sp-96#64) &&& 15#64 = 0#64 := by
  exact aligned_sub sp 96#64 h (by decide +kernel)

private theorem return_from_emission {base : Word} (c : Invocation base) {s selected : Arm64.State}
    (atTail : AtWrapper base c.cpu s 356)
    (arithmetic : PlanExecution (layout c.cpu) stages (captured c.cpu).mem s.mem)
    (copied : Emission (layout c.cpu) s selected) :
    ReturnFacts c.cpu (runDecoded release selected) ∧ (runDecoded release selected).mem = selected.mem := by
  have sp : selected.sp + 960#64 = c.cpu.sp - 96#64 := by
    rw [copied.stack, atTail.pointers.work, layout]
    bv_omega
  have aligned : ((selected.sp + (960#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change ((selected.sp + 960#64) &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (saved_aligned _ (beq_iff_eq.mp c.aligned))
  have readable (i : Fin 12) :
      selected.mem.canRead (selected.sp + (960#12).zeroExtend 64 + BitVec.ofNat 64 (8*i.val)) 8 = true := by
    change selected.mem.canRead (selected.sp + 960#64 + BitVec.ofNat 64 (8*i.val)) 8 = true
    rw [sp, copied.memory, selectMemory]
    apply writeWords_canRead
    apply atTail.context.readable
    exact caller_region_read _ _ (saved_valid c) (fun p hit => c.readStack p (saved_inside c p hit)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have leave := leave_caller selected (960#12) aligned readable
  have body : runDecoded release selected = restoreState (releaseLocals selected 960) 96#64 := leave
  have released : (releaseLocals selected 960).sp = c.cpu.sp-96#64 := sp
  have holds (i : Fin 12) :
      (releaseLocals selected 960).mem.read64
        ((releaseLocals selected 960).sp + BitVec.ofNat 64 (8*i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    rw [released]
    change selected.mem.read64 (c.cpu.sp-96#64 + BitVec.ofNat 64 (8*i.val)) = _
    apply Eq.trans (b := (frameMem c.cpu 96#64).read64 (c.cpu.sp-96#64 + BitVec.ofNat 64 (8*i.val)))
    · apply read64_eq_of_cells
      intro j
      let p := (c.cpu.sp-96#64) + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val
      have inSaved : (savedRegion c.cpu).Contains p := by
        change (savedRegion c.cpu).Contains ((savedRegion c.cpu).base + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 j.val)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ (saved_valid c) _ (by change 8*i.val+j.val < 96; have := i.isLt; have := j.isLt; omega)
      have noOutput : ¬(pointRegion (layout c.cpu).destination).Contains p :=
        fun h => c.stackOutput p ⟨saved_inside c p inSaved, h⟩
      have noSpill : ¬(layout c.cpu).spill.Contains p := by
        rw [saved_slice] at inSaved
        rw [spill_slice]
        exact fun h => slices_disjoint _ 0 384 1344 96 c.stackValid (by decide)
          (by change 1440 ≤ 1440; decide) (by decide) (by decide) p ⟨h, inSaved⟩
      have noWork : ¬(workRegion (layout c.cpu)).Contains p := by
        rw [saved_slice] at inSaved
        rw [work_slice]
        exact fun h => slices_disjoint _ 384 960 1344 96 c.stackValid (by decide)
          (by change 1440 ≤ 1440; decide) (by decide) (by decide) p ⟨h, inSaved⟩
      change selected.mem.cells p = _
      rw [copied.memory, selectMemory]
      have write := writeWords_outside s.mem (layout c.cpu).destination
        (BlsG1Double.selectWord s.mem (layout c.cpu).source (computedBase (layout c.cpu))
          (zeroPair (inputValue (layout c.cpu) s.mem 2))) 36 p (caller_outside_delta _ c.outputValid _ noOutput)
      exact write.trans ((arithmetic.outside (layout_valid c) p noSpill noWork).trans
        (congrArg (fun mem : Arm64.Memory => mem.cells p) (capture_spec c).memory))
    · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [body]
  · exact holds 1
  · change (releaseLocals selected 960).sp + 96#64 = c.cpu.sp
    rw [released, BitVec.sub_add_cancel]
  · exact copied.running.trans atTail.live
  · exact fun i => (restored_register _ _ i).trans (holds i)
  · rfl

theorem returned {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 356)
    (arithmetic : PlanExecution (layout c.cpu) stages (captured c.cpu).mem s.mem) :
    ReturnFacts c.cpu (finished s) ∧ (finished s).mem = (emitted s).mem :=
  return_from_emission c atTail arithmetic (emission c atTail)

theorem return_path {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 356)
    (arithmetic : PlanExecution (layout c.cpu) stages (captured c.cpu).mem s.mem)
    (loaded : ImagesLoaded base (emitted s)) :
    ∃ trace, Replay (Image.wrapper.program base) (emitted s) release trace (finished s) ∧
      LinkedExecution base (emitted s) trace (finished s) := by
  have location : (emitted s).pc = base + BitVec.ofNat 64 484 := by
    rw [(emission c atTail).pc, atTail.pc, BitVec.add_assoc]; rfl
  have check := scalar_fragments.2.2.2.2.2
  obtain ⟨trace, walked⟩ := fragment_replay check location (loaded .wrapper) (returned c atTail arithmetic).1.live
  exact ⟨trace, walked, replay_linked (routine := .wrapper) walked (checkStraightLine_permitted check)⟩

end Crypto.BlsG2Double.ARM64
