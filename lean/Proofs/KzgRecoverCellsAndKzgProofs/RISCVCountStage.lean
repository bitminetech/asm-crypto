import Proofs.KzgRecoverCellsAndKzgProofs.RISCVReport

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Gate (runChecks trace)
open Crypto.Kzg.BatchImages.RISCV64 (leave locals)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Poly1305.RISCV64 (frameSlotAddress)
variable {c : Context} {v : Input} {s t : CPU} {ptr : Address}

def Rejected (v : Input) (s t : CPU) : Prop :=
    reference v = (t.reg 10,none) ∧
    t.reg 2 = s.reg 2 + BitVec.ofNat 64 (locals .recover + 112) ∧
    t.pc = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (locals .recover)) &&& ~~~(1#64) ∧
    t.mem = s.mem ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
      s.mem.read64 (frameSlotAddress (locals .recover) s slot)

structure CountStage (c : Context) (v : Input) (ptr : Address) (s : CPU) : Prop where
  entry : Gate.Entry v c.base ptr s
  image : Installed c s
  grants : Counts c s
  space : BatchResult.required 0 ≤ v.capacity
  report : route v ≠ .proceed → Denial c (route v) (runChecks s)

def rejectedLog (v : Input) (s : CPU) := trace s ++ exitLog (route v) (runChecks s)

theorem CountStage.stop (h : CountStage c v ptr s) (bad : route v ≠ .proceed) :
    Path c s (rejectedLog v s) (denied (route v) (runChecks s)) ∧
    Rejected v s (denied (route v) (runChecks s)) := by
  have done := Gate.returned h.entry h.space bad
  exact ⟨h.grants.rejected h.entry h.image bad (h.report bad) done.1,done.2⟩

theorem exitBound (r : Route) (s : CPU) : (exitLog r s).length ≤ 17 := by
  cases r
  · exact (by decide : 16 ≤ 17)
  · exact (by decide : 16 ≤ 17)
  · exact Nat.le_refl _
  · exact (by decide : 15 ≤ 17)

theorem CountStage.paired (h : CountStage c v ptr s) (g : CountStage c v ptr t)
    (sp : s.reg 2 = t.reg 2)
    (bad : route v ≠ .proceed) :
    rejectedLog v s = rejectedLog v t ∧ (rejectedLog v s).length ≤ 23 := by
  obtain ⟨head,_,size⟩ := Gate.paired h.entry g.entry
  have left := Gate.result h.entry
  have right := Gate.result g.entry
  refine ⟨congrArg₂ List.append head ?_,?_⟩
  · apply exitSame bad left.1 right.1
    rw [Gate.stack,Gate.stack,sp]
  · rw [rejectedLog,List.length_append]
    exact Nat.add_le_add size (exitBound _ _)

#print axioms CountStage.stop
#print axioms exitBound
#print axioms CountStage.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
