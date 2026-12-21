import Proofs.KzgRecoverCellsAndKzgProofs.X86Reach

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open BatchResult (required)

variable {l : Layout} {v : Input} {s t : Cpu} {c : Context}

theorem shortMark (pc : s.rip = t.rip) :
    rangeEvents (code .short) s = rangeEvents (code .short) t := by
  exact congrArg (fun p => [(p,reportShort,[])]) pc

theorem reportStack (s : Cpu) (live : s.ms = none) :
    (report s).regs.get .rsp = s.regs.get .rsp := by
  rw [report,reportShort,step_mov_reg_imm _ _ _ (show Live s from live)]
  rfl

private theorem beforeEq (s : Cpu) : beforeLeave .recover s = report (guarded s) := rfl

attribute [local irreducible] guarded

theorem shortSame (h : Entry l v s) (g : Entry l v t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    shortLog s = shortLog t := by
  have pos : (guarded s).rip = (guarded t).rip := by rw [h.branch.1,g.branch.1,pc]
  have stackEq : stack s = stack t := by simp only [stack,sp]
  have stk : (guarded s).regs.get .rsp = (guarded t).regs.get .rsp :=
    congrArg Registers.top (show bank (guarded s) = bank (guarded t) by
      rw [h.guardedArgs,g.guardedArgs,initial,initial,stackEq])
  refine congrArg₂ List.append (congrArg₂ List.append (h.frontTrace g pc sp) (shortMark pos)) ?_
  rw [beforeEq,beforeEq]
  have one := report_effect (guarded s) h.running
  have two := report_effect (guarded t) g.running
  rw [ExitTrace.return_events _ one.2.2.2,ExitTrace.return_events _ two.2.2.2,
    reportStack _ h.running,reportStack _ g.running,one.2.1,two.2.1,pos,stk]

theorem costs (s : Cpu) :
    (shortLog s).length = 27 ∧ (prelude s).length = 21 := ⟨rfl,rfl⟩

#print axioms shortMark
#print axioms reportStack
#print axioms shortSame
#print axioms costs
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
