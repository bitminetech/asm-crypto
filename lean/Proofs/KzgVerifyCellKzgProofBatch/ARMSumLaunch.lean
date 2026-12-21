import Proofs.KzgVerifyCellKzgProofBatch.ARMSumVisit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

def launch (c : Context) (s : State) := Calls.entered call c.base (args (located s))

def trace (c : Context) (s : State) :=
  decodedEvents (code .args) (located s) ++
    Calls.callLog call c.base (args (located s)).sp

attribute [local irreducible] args located

theorem Visit.path (h : Visit c l v p y u i s) : Path c (located s) (trace c s) (launch c s) := by
  have placed := Blocks.sameImage h.fetch.image h.fetch.effect.2.2.1
  have live := h.ready.1.2.2.2.2.2.2.2.2.2.trans h.fetch.live
  have setup : Path c (located s) (decodedEvents (code .args) (located s)) (args (located s)) := by
    unfold args
    exact replay (c := c) .args _ h.fetch.effect.1 placed (by unfold args at live;exact live)
  have after := Blocks.sameImage h.fetch.image h.ready.2.1
  have step := Calls.call_replay (base := c.base) (args (located s)) member h.ready.2.2.1 after live
  exact setup.append step

theorem Visit.paired (h : Visit c l v p y u i s) (g : Visit c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (launch c s) ∧ Path c t log (launch c t) ∧ log.length = 11 := by
  obtain ⟨log,left,right,n⟩ := h.fetch.paired g.fetch same
  have sp := h.fetch.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.fetch.bank.sp.symm)
  have addr := h.fetch.effect.2.1.1.trans (sp.trans g.fetch.effect.2.1.1.symm)
  have setup := args_trace _ _ h.read g.read
    (h.fetch.effect.1.trans g.fetch.effect.1.symm) addr
  have eq : trace c s = trace c t := by
    rw [trace,trace,setup,h.ready.1.1,g.ready.1.1,sp]
  refine ⟨_,left.append h.path,right.append (eq.symm ▸ g.path),?_⟩
  rw [List.length_append,n];rfl

theorem Visit.fields (h : Visit c l v p y u i s) :
    (launch c s).readReg64 .x0 = (Totals.cell l v h.index).base ∧
    (launch c s).readReg64 .x1 = (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.cell l v i).base ∧
    (launch c s).readReg64 .x2 = (stack u).body + 112#64 ∧
    (launch c s).sp = (stack u).body ∧
    (launch c s).readReg64 .lr = CellRoutine.link 4 call c.base := by
  obtain ⟨keep,_,_,a,b,d,_⟩ := h.ready
  exact ⟨a,b,d,keep.1.trans h.fetch.bank.sp,rfl⟩

#print axioms Visit.path
#print axioms Visit.paired
#print axioms Visit.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
