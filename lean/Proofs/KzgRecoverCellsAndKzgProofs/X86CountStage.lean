import Proofs.KzgRecoverCellsAndKzgProofs.X86Report

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Gate (runChecks trace)
open Crypto.Kzg.BatchImages.X86_64 (leave locals)
open X86 (canonical)
variable {c : Context} {v : Input} {s t : Cpu} {ptr : Address}

def Rejected (v : Input) (s t : Cpu) : Prop :=
    reference v = (t.regs.get .rax,none) ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.regs.get .rsp = s.regs.get .rsp + locals .recover + 56#64 ∧
    t.rip = s.mem.readSize .q (s.regs.get .rsp + locals .recover + 48#64) ∧ t.mem = s.mem ∧
    ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
      s.mem.readSize .q (s.regs.get .rsp + locals .recover + BitVec.ofNat 64 (8 * (5 - i.val)))

structure CountStage (c : Context) (v : Input) (ptr : Address) (s : Cpu) : Prop where
  entry : Gate.Entry v c.base ptr s
  image : Installed c s
  grants : Counts c s
  space : BatchResult.required 0 ≤ v.capacity
  report : route v ≠ .proceed → Denial c (route v) (runChecks s)
  target : canonical (c.base + 1339#64) = true
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + locals .recover + 48#64)) = true

def rejectedLog (v : Input) (s : Cpu) := trace s ++ exitLog (route v) (runChecks s)

theorem CountStage.stop (h : CountStage c v ptr s) (bad : route v ≠ .proceed) :
    Path c s (rejectedLog v s) (denied (route v) (runChecks s)) ∧
    Rejected v s (denied (route v) (runChecks s)) := by
  have done := Gate.returned h.entry h.space bad h.target h.link
  exact ⟨h.grants.rejected h.entry h.image bad (h.report bad) done.1,done.2⟩

theorem exitBound (r : Route) (s : Cpu) : (exitLog r s).length ≤ 10 := by
  cases r
  · exact (by decide : 9 ≤ 10)
  · exact (by decide : 9 ≤ 10)
  · exact Nat.le_refl _
  · exact (by decide : 8 ≤ 10)

theorem CountStage.paired (h : CountStage c v ptr s) (g : CountStage c v ptr t)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (bad : route v ≠ .proceed) :
    rejectedLog v s = rejectedLog v t ∧ (rejectedLog v s).length ≤ 16 := by
  obtain ⟨head,_,size⟩ := Gate.paired h.entry g.entry
  have left := Gate.result h.entry
  have right := Gate.result g.entry
  refine ⟨congrArg₂ List.append head ?_,?_⟩
  · apply exitSame bad left.1 right.1 _ left.2.2 right.2.2 h.target
    rw [(Gate.stack h.entry).1,(Gate.stack g.entry).1,sp]
  · rw [rejectedLog,List.length_append]
    exact Nat.add_le_add size (exitBound _ _)

#print axioms CountStage.stop
#print axioms exitBound
#print axioms CountStage.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
