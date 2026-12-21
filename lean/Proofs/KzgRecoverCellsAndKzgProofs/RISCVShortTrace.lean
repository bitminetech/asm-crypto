import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReach

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.BatchImages.RISCV64
open BatchResult (required)
open Crypto.RISCV64 (Access)
variable {l : Layout} {v : Input} {s t : CPU} {c : Context}

theorem shortMark (pc : s.pc = t.pc) :
    observations (code .short) s = observations (code .short) t := by
  exact congrArg (fun p => [[Access.fetch p 2]]) pc

theorem reportStack (s : CPU) :
    (report s).reg 2#5 = s.reg 2#5 := by
  change (s.put 10 1).reg 2#5 = _
  simp [CPU.reg,CPU.put]

private theorem beforeEq (s : CPU) : beforeLeave .recover s = report (guarded s) := rfl

attribute [local irreducible] guarded

theorem shortSame (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    shortLog s = shortLog t := by
  have pos : (guarded s).pc = (guarded t).pc := by rw [h.branch.1,g.branch.1,pc]
  have stackEq : stack s = stack t := by simp only [stack,sp]
  have stk : (guarded s).reg 2 = (guarded t).reg 2 :=
    congrArg Registers.top (show bank (guarded s) = bank (guarded t) by
      rw [h.guardedArgs,g.guardedArgs,initial,initial,stackEq])
  refine congrArg₂ List.append (congrArg₂ List.append (h.frontTrace g pc sp) (shortMark pos)) ?_
  rw [beforeEq,beforeEq]
  have one := report_effect (guarded s)
  have two := report_effect (guarded t)
  have eq := ExitTrace.return_events (report (guarded s)) (report (guarded t))
    (by rw [one.2.1,two.2.1,pos]) (by rw [reportStack,reportStack]; exact stk)
  rw [log,log] at eq
  exact eq

private theorem length (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i ops ih => simp only [observations,List.length_cons,ih]

theorem costs (s : CPU) :
    (shortLog s).length = 41 ∧ (prelude s).length = 27 := by
  simp only [shortLog,prelude,front,List.length_append,length]
  exact ⟨rfl,rfl⟩

#print axioms shortMark
#print axioms reportStack
#print axioms shortSame
#print axioms costs
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
