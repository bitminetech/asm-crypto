import Proofs.KzgRecoverCellsAndKzgProofs.ARMReport

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Gate (runChecks trace)
open Crypto.Kzg.BatchImages.ARM64 (leave)
open Crypto.HMACSHA256.ARM64 (savedRegister)
variable {c : Context} {v : Input} {s t : State} {ptr : Address}

def Rejected (v : Input) (s t : State) : Prop :=
    reference v = (t.readReg64 .x0,none) ∧
    t.status = s.status ∧ t.sp = s.sp + 96#64 ∧ t.pc = s.mem.read64 (s.sp + 8#64) ∧
    t.mem = s.mem ∧ ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val))

structure CountStage (c : Context) (v : Input) (ptr : Address) (s : State) : Prop where
  entry : Gate.Entry v c.base ptr s
  image : Installed c s
  grants : Counts c s
  space : BatchResult.required 0 ≤ v.capacity
  report : route v ≠ .proceed → Denial c (route v) (runChecks s)
  frame : ExitTrace.Readable s

def rejectedLog (v : Input) (s : State) := trace s ++ exitLog (route v) (runChecks s)

theorem CountStage.stop (h : CountStage c v ptr s) (bad : route v ≠ .proceed) :
    Path c s (rejectedLog v s) (denied (route v) (runChecks s)) ∧
    Rejected v s (denied (route v) (runChecks s)) := by
  have done := Gate.returned h.entry h.space bad h.frame.1 h.frame.2
  exact ⟨h.grants.rejected h.entry h.image bad (h.report bad) done.1,done.2⟩

theorem exitBound (r : Route) (s : State) : (exitLog r s).length ≤ 8 := by
  cases r
  · exact (by decide : 8 ≤ 8)
  · exact (by decide : 8 ≤ 8)
  · exact Nat.le_refl _
  · exact (by decide : 7 ≤ 8)

theorem CountStage.paired (h : CountStage c v ptr s) (g : CountStage c v ptr t)
    (sp : s.sp = t.sp)
    (ret : s.mem.read64 (s.sp + 8#64) = t.mem.read64 (t.sp + 8#64))
    (bad : route v ≠ .proceed) :
    rejectedLog v s = rejectedLog v t ∧ (rejectedLog v s).length ≤ 15 := by
  obtain ⟨head,_,size⟩ := Gate.paired h.entry g.entry sp
  have left := Gate.result h.entry
  have right := Gate.result g.entry
  refine ⟨congrArg₂ List.append head ?_,?_⟩
  · have read {s : State} (h : CountStage c v ptr s) : ExitTrace.Readable (runChecks s) := by
      unfold ExitTrace.Readable BatchImages.ARM64.frameBase
      rw [Gate.stack h.entry,(Gate.result h.entry).2.1]
      exact h.frame
    apply exitSame bad left.1 right.1 _ (read h) (read g)
    · rw [left.2.1,right.2.1,Gate.stack h.entry,Gate.stack g.entry]
      exact ret
    · rw [Gate.stack h.entry,Gate.stack g.entry,sp]
  · rw [rejectedLog,List.length_append]
    exact Nat.add_le_add size (exitBound _ _)

#print axioms CountStage.stop
#print axioms exitBound
#print axioms CountStage.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
