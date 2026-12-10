import Proofs.BlsG1Add.ARMStandardStart
import Proofs.BlsG1Add.ARMStandardDoubleCall
import Proofs.BlsG1Double.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.ARM64
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted leave_caller releaseLocals)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem read64_eq_of_cells restored_register restoreState writeWords_word)

def statusSet (s : Arm64.State) : Arm64.State := (s.writeReg64 .x0 0#64).advancePC

def finished (s : Arm64.State) : Arm64.State := runDecoded release s

structure CanReturn {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  stack : s.sp = (layout c.cpu).work
  pc : s.pc = base+616#64
  live : s.status = .Running
  code : ImagesLoaded base s
  ctx : Context base c.cpu s
  saved : ∀ p, (savedRegion c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p

theorem finish_result {base : Word} (c : Invocation base) {s : Arm64.State}
    (ready : CanReturn c s) :
    BlsG1Double.ARM64.ReturnFacts c.cpu (finished s) ∧
      (finished s).mem = s.mem ∧ (finished s).readReg64 .x0 = 0#64 := by
  have sp : (statusSet s).sp + 720#64 = c.cpu.sp - 96#64 := by
    change s.sp + 720#64 = _
    rw [ready.stack, layout]
    bv_omega
  have aligned : (((statusSet s).sp + (720#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change (((statusSet s).sp + 720#64) &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (aligned_sub _ 96#64 (beq_iff_eq.mp c.aligned) (by decide))
  have readable (i : Fin 12) :
      (statusSet s).mem.canRead ((statusSet s).sp + (720#12).zeroExtend 64 + BitVec.ofNat 64 (8 * (Fin.val i))) 8 = true := by
    change s.mem.canRead ((statusSet s).sp + 720#64 + BitVec.ofNat 64 (8 * (Fin.val i))) 8 = true
    rw [sp]
    apply ready.ctx.readable
    exact caller_region_read _ _ (saved_valid c) (fun p hit => c.readStack p (saved_inside c p hit)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have leave : finished s = restoreState (releaseLocals (statusSet s) 720) 96#64 := by
    change runDecoded (Crypto.Poly1305.ARM64.callerLeave 720#12) (statusSet s) = _
    exact leave_caller (statusSet s) 720#12 aligned readable
  have released : (releaseLocals (statusSet s) 720).sp = c.cpu.sp-96#64 := sp
  have holds (i : Fin 12) :
      (releaseLocals (statusSet s) 720).mem.read64
        ((releaseLocals (statusSet s) 720).sp + BitVec.ofNat 64 (8 * (Fin.val i))) =
      c.cpu.readReg64 (savedRegister (Fin.val i)) := by
    rw [released]
    change s.mem.read64 (c.cpu.sp-96#64 + BitVec.ofNat 64 (8 * (Fin.val i))) = _
    apply Eq.trans (b := (frameMem c.cpu 96#64).read64 (c.cpu.sp-96#64 + BitVec.ofNat 64 (8 * (Fin.val i))))
    · apply read64_eq_of_cells
      intro j
      apply ready.saved
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _
        (by change 8 * (Fin.val i) + (Fin.val j) < 96; have := i.isLt; have := j.isLt; omega)
    · exact writeWords_word _ _ _ 12 (Fin.val i) i.isLt (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> rw [leave]
  · exact holds 1
  · change (releaseLocals (statusSet s) 720).sp + 96#64 = c.cpu.sp
    rw [released, BitVec.sub_add_cancel]
  · exact ready.live
  · exact fun i => (restored_register _ _ i).trans (holds i)
  · rfl
  · simp (config := {decide := true}) [restoreState, statusSet, releaseLocals, Crypto.HMACSHA256.ARM64.restoreRegs,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.Reg.x0, Arm64.RegFile.read, Arm64.RegFile.write]

theorem finish_path {base : Word} (c : Invocation base) {s : Arm64.State}
    (ready : CanReturn c s) : ∃ events,
      Replay (Image.wrapper.program base) s release events (finished s) ∧
      FamilyPath base s events (finished s) := by
  have check := local_sites.2.2.2.2.2.2
  obtain ⟨events, seen⟩ := fragment_replay check ready.pc (ready.code .wrapper) (finish_result c ready).1.live
  exact ⟨events, seen, to_family_path (replay_linked (routine := .wrapper) seen (checkStraightLine_permitted check))⟩

end Crypto.BlsG1Add.Standard.ARM64
