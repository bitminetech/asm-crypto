import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateAddPair

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

attribute [local irreducible] added addEntry total addBase

private theorem callSaved (s : CPU) (c : Context) :
    let w := Calls.entered (call .add) c.base s
    Arrays.Keep s w ∧ w.reg 25 = s.reg 25 ∧ w.reg 27 = s.reg 27 ∧ w.reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,CPU.put,CPU.reg]

theorem AddSite.returned (h : AddSite c l v p y es u i j sum coeff s) :
    (added c s).pc = c.base + 950#64 ∧
    (added c s).reg 2 = (stack u).body := by
  have ret := h.effect.1
  refine ⟨ret.pc.trans h.visit.fields.2.2.2.2,?_⟩
  exact ret.stack.trans h.visit.fields.2.2.2.1

theorem AddSite.saved (h : AddSite c l v p y es u i j sum coeff s) :
    Arrays.Keep s (added c s) ∧
    (added c s).reg 25 = BitVec.ofNat 64 i ∧
    (added c s).reg 27 = BitVec.ofNat 64 j ∧
    (added c s).reg 26 = (Accumulator.area l v).base := by
  have ret := h.effect.1
  obtain ⟨prior,_,_,_,_,_,idx,buf,dst⟩ := h.visit.ready
  have edge : Arrays.Keep (total s) (addEntry c s) ∧
      (addEntry c s).reg 25 = (total s).reg 25 ∧
      (addEntry c s).reg 27 = (total s).reg 27 ∧
      (addEntry c s).reg 26 = (total s).reg 26 := by
    unfold addEntry launch
    exact callSaved _ _
  have dest : (added c s).reg 27 = (addEntry c s).reg 27 := by
    unfold added
    exact FrAdd.RISCV64.Quotient.preserves_registers _ 27#5 (by decide)
  have area : (added c s).reg 26 = (addEntry c s).reg 26 := by
    unfold added
    exact FrAdd.RISCV64.Quotient.preserves_registers _ 26#5 (by decide)
  refine ⟨(prior.trans edge.1).trans ?_,ret.root.trans (edge.2.1.trans idx),
    dest.trans (edge.2.2.1.trans dst),area.trans (edge.2.2.2.trans buf)⟩
  exact ⟨ret.stack,ret.dest,ret.source,ret.count,ret.index,ret.input,ret.output,ret.inverse,ret.cursor⟩

#print axioms AddSite.returned
#print axioms AddSite.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
