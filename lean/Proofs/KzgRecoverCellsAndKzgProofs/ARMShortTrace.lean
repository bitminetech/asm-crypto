import Proofs.KzgRecoverCellsAndKzgProofs.ARMReach

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open BatchResult (required)
open Crypto.HMACSHA256.ARM64 (frameMem)
variable {l : Layout} {v : Input} {s t : State} {c : Context}

theorem shortMark (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .short) s = decodedEvents (code .short) t := by
  simp (config := {decide := true}) [code,reportShort,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,State.advancePC,pc,sp]

theorem reportStack (s : State) :
    (report s).sp = s.sp := by
  rfl

private theorem beforeEq (s : State) : beforeLeave .recover s = report (guarded s) := rfl

attribute [local irreducible] guarded

theorem shortSame (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ret : (frameMem s 96).read64 (s.sp - 96#64 + 8#64) =
      (frameMem t 96).read64 (t.sp - 96#64 + 8#64)) :
    shortLog s = shortLog t := by
  have pos : (guarded s).pc = (guarded t).pc := by rw [h.branch.1,g.branch.1,pc]
  have stackEq : stack s = stack t := by simp only [stack,sp]
  have stk : (guarded s).sp = (guarded t).sp :=
    congrArg Registers.top (show bank (guarded s) = bank (guarded t) by
      rw [h.guardedArgs,g.guardedArgs,initial,initial,stackEq])
  refine congrArg₂ List.append (congrArg₂ List.append (h.frontTrace g pc sp) (shortMark pos stk)) ?_
  rw [beforeEq,beforeEq]
  have one := report_effect (guarded s)
  have two := report_effect (guarded t)
  have top {s : State} (h : Entry l v s) : (report (guarded s)).sp = s.sp - 96#64 :=
    (reportStack _).trans (congrArg Registers.top h.guardedArgs)
  have mem {s : State} (h : Entry l v s) : (report (guarded s)).mem = frameMem s 96 :=
    (report_effect _).2.2.1.trans h.branch.2
  have readable {s : State} (h : Entry l v s) : ExitTrace.Readable (report (guarded s)) := by
    unfold ExitTrace.Readable frameBase
    rw [top h,mem h,h.frame.aligned]
    exact ⟨rfl,h.frame.read⟩
  rw [ExitTrace.return_events _ (readable h),ExitTrace.return_events _ (readable g),
    top h,top g,mem h,mem g,ret,one.2.1,two.2.1,pos,sp]

theorem costs (s : State) :
    (shortLog s).length = 26 ∧ (prelude s).length = 20 := ⟨rfl,rfl⟩

#print axioms shortMark
#print axioms reportStack
#print axioms shortSame
#print axioms costs
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
