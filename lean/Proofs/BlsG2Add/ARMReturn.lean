import Proofs.BlsG2Add.ARMStart
import Proofs.BlsG2Add.ARMSelectCode
import Proofs.BlsG2Double.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted callerLeave leave_caller releaseLocals run_append)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word restored_register restoreState)

structure ReturnFacts (initial out : Arm64.State) : Prop where
  returns : out.pc = initial.readReg64 .lr
  stack : out.sp = initial.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)

structure ReturnReady {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = base + 1232#64
  stack : s.sp = (layout c.cpu).work
  live : s.status = .Running
  code : ImagesLoaded base s
  context : Context base c.cpu s
  saved : ∀ p, (savedRegion c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p

def finished (s : Arm64.State) := runDecoded release s

theorem return_facts {base : Word} (c : Invocation base) {s : Arm64.State} (ready : ReturnReady c s) :
    ReturnFacts c.cpu (finished s) ∧ (finished s).mem = s.mem ∧
      (finished s).readReg64 .x0 = 0#64 := by
  let reset := Crypto.ChaCha20.ARM64.execute (.moveWide .W64 .MOVZ .x0 0 0) s
  have sp : reset.sp + 1056#64 = c.cpu.sp - 96#64 := by
    change s.sp + 1056#64 = c.cpu.sp - 96#64
    rw [ready.stack,layout]
    bv_omega
  have aligned : ((reset.sp + (1056#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change ((reset.sp + 1056#64) &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide))
  have readable (i : Fin 12) :
      reset.mem.canRead (reset.sp + (1056#12).zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change s.mem.canRead (reset.sp + 1056#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [sp]
    apply ready.context.readable
    exact caller_region_read _ _ (saved_valid c) (fun p hit => c.readStack p (saved_inside c p hit)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have body : finished s = restoreState (releaseLocals reset 1056) 96#64 := leave_caller reset (1056#12) aligned readable
  have released : (releaseLocals reset 1056).sp = c.cpu.sp-96#64 := sp
  have holds (i : Fin 12) :
      (releaseLocals reset 1056).mem.read64
        ((releaseLocals reset 1056).sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    rw [released]
    change s.mem.read64 (c.cpu.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) = _
    apply Eq.trans (b := (frameMem c.cpu 96#64).read64 (c.cpu.sp-96#64 + BitVec.ofNat 64 (8 * i.val)))
    · apply read64_eq_of_cells
      intro j
      apply ready.saved
      change (savedRegion c.cpu).Contains ((savedRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _
        (by change 8 * i.val+j.val < 96; have := i.isLt; have := j.isLt; omega)
    · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> rw [body]
  · exact holds 1
  · change (releaseLocals reset 1056).sp + 96#64 = c.cpu.sp
    rw [released,BitVec.sub_add_cancel]
  · exact ready.live
  · exact fun i => (restored_register _ _ i).trans (holds i)
  · rfl
  · rfl

theorem return_path {base : Word} (c : Invocation base) {s : Arm64.State} (ready : ReturnReady c s) :
    ∃ trace, Replay (Image.wrapper.program base) s release trace (finished s) ∧
      LinkedExecution base s trace (finished s) := by
  have check := selector_replay_sites.2.2.2.2
  obtain ⟨trace,walked⟩ := fragment_replay check ready.pc (ready.code .wrapper) (return_facts c ready).1.live
  exact ⟨trace,walked,replay_linked (routine := .wrapper) walked (checkStraightLine_permitted check)⟩

end Crypto.BlsG2Add.ARM64
