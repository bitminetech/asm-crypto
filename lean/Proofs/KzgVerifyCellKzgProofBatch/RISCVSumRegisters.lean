import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumAccess

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

attribute [local irreducible] args located launch result

private theorem callSaved (s : CPU) (c : Context) :
    let w := Calls.entered call c.base s
    Arrays.Keep s w ∧ w.reg 25 = s.reg 25 ∧ w.reg 27 = s.reg 27 := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,CPU.put,CPU.reg]

theorem Site.returned (h : Site c l v p y u i s) :
    (result c s).pc = c.base + 706#64 ∧
    (result c s).reg 2 = (stack u).body := by
  have ret := h.effect.1
  refine ⟨ret.pc.trans h.visit.fields.2.2.2.2,?_⟩
  exact ret.stack.trans h.visit.fields.2.2.2.1

theorem Site.saved (h : Site c l v p y u i s) :
    Arrays.Keep s (result c s) ∧
    (result c s).reg 25 = BitVec.ofNat 64 i ∧
    (result c s).reg 27 = (Totals.cell l v h.visit.index).base := by
  have ret := h.effect.1
  obtain ⟨prior,_,_,_,_,_,idx,dst⟩ := h.visit.ready
  have edge : Arrays.Keep (args (located s)) (launch c s) ∧
      (launch c s).reg 25 = (args (located s)).reg 25 ∧
      (launch c s).reg 27 = (args (located s)).reg 27 := by
    unfold launch
    exact callSaved _ _
  have dest : (result c s).reg 27 = (launch c s).reg 27 := by
    unfold result
    exact FrAdd.RISCV64.Quotient.preserves_registers _ 27#5 (by decide)
  refine ⟨(prior.trans edge.1).trans ?_,ret.root.trans (edge.2.1.trans idx),
    dest.trans (edge.2.2.trans dst)⟩
  exact ⟨ret.stack,ret.dest,ret.source,ret.count,ret.index,ret.input,ret.output,ret.inverse,ret.cursor⟩

#print axioms Site.returned
#print axioms Site.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
