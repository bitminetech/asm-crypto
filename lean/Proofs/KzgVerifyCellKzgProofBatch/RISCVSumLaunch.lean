import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumVisit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

def launch (c : Context) (s : CPU) := Calls.entered call c.base (args (located s))

def trace (_c : Context) (s : CPU) :=
  observations (code .args) (located s) ++
    [[Access.fetch (args (located s)).pc 4]]

attribute [local irreducible] args located

theorem Visit.path (h : Visit c l v p y u i s) : Path c (located s) (trace c s) (launch c s) := by
  have placed := Blocks.sameImage h.fetch.image h.fetch.effect.2.2.1
  have setup : Path c (located s) (observations (code .args) (located s)) (args (located s)) := by
    unfold args
    exact replay (c := c) .args _ h.fetch.effect.1 placed h.rights
  have after := Blocks.sameImage h.fetch.image h.ready.2.1
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) (args (located s)) member
    h.ready.2.2.1 after.1.bytes after.2
  have step : Placed.Path .verify c.base (args (located s))
      [(Calls.call call).accesses (args (located s))]
      ((Calls.call call).step (args (located s))) := .step fetch grant (.nil _)
  rw [seen,out] at step
  exact setup.append step

theorem Visit.paired (h : Visit c l v p y u i s) (g : Visit c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (launch c s) ∧ Path c t log (launch c t) ∧ log.length = 14 := by
  obtain ⟨log,left,right,n⟩ := h.fetch.paired g.fetch same
  have sp := h.fetch.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.fetch.bank.sp.symm)
  have addr := h.fetch.effect.2.1.1.trans (sp.trans g.fetch.effect.2.1.1.symm)
  have setup := args_trace _ _
    (h.fetch.effect.1.trans g.fetch.effect.1.symm) addr
  have eq : trace c s = trace c t := by
    rw [trace,trace,setup,h.ready.2.2.1,g.ready.2.2.1]
  refine ⟨_,left.append h.path,right.append (eq.symm ▸ g.path),?_⟩
  rw [List.length_append,n];rfl

theorem Visit.fields (h : Visit c l v p y u i s) :
    (launch c s).reg 10 = (Totals.cell l v h.index).base ∧
    (launch c s).reg 11 = (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.cell l v i).base ∧
    (launch c s).reg 12 = (stack u).body + 112#64 ∧
    (launch c s).reg 2 = (stack u).body ∧
    (launch c s).reg 1 = CellRoutine.link 4 call c.base := by
  obtain ⟨keep,_,_,a,b,d,_⟩ := h.ready
  have fields (z : CPU) :
      let q := Calls.entered call c.base z
      q.reg 10 = z.reg 10 ∧ q.reg 11 = z.reg 11 ∧ q.reg 12 = z.reg 12 ∧
      q.reg 2 = z.reg 2 ∧ q.reg 1 = CellRoutine.link 4 call c.base := by
    simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]
  obtain ⟨aa,bb,dd,stack,link⟩ := fields (args (located s))
  exact ⟨aa.trans a,bb.trans b,dd.trans d,stack.trans (keep.1.trans h.fetch.bank.sp),link⟩

#print axioms Visit.path
#print axioms Visit.paired
#print axioms Visit.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
