import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateAddPair

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

attribute [local irreducible] added addEntry total addBase

private theorem callSaved (s : State) (c : Context) :
    let w := Calls.entered (call .add) c.base s
    Arrays.Keep s w ∧ w.readReg64 .x28 = s.readReg64 .x28 ∧ w.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]

theorem AddSite.returned (h : AddSite c l v p y es u i j sum coeff s) :
    (added c s).pc = c.base + 1216#64 ∧
    (added c s).sp = (stack u).body := by
  have ret := h.effect.1
  refine ⟨ret.pc.trans h.visit.fields.2.2.2.2,?_⟩
  exact ret.stack.trans h.visit.fields.2.2.2.1

theorem AddSite.saved (h : AddSite c l v p y es u i j sum coeff s) :
    Arrays.Keep s (added c s) ∧
    (added c s).readReg64 .x27 = BitVec.ofNat 64 i ∧
    (added c s).readReg64 .x28 = (Accumulator.area l v).base := by
  have ret := h.effect.1
  obtain ⟨prior,_,_,_,_,_,idx,dst⟩ := h.visit.ready
  have edge : Arrays.Keep (total s) (addEntry c s) ∧
      (addEntry c s).readReg64 .x28 = (total s).readReg64 .x28 ∧
      (addEntry c s).readReg64 .x27 = (total s).readReg64 .x27 := by
    unfold addEntry launch
    exact callSaved _ _
  have dest : (added c s).readReg64 .x28 = (addEntry c s).readReg64 .x28 := by
    unfold added
    exact (FrAdd.ARM64.Quotient.serial_registers (addEntry c s)).regs 28#5 (by decide)
  refine ⟨(prior.trans edge.1).trans ?_,ret.root.trans (edge.2.2.trans idx),
    dest.trans (edge.2.1.trans dst)⟩
  have live := (prior.trans edge.1).2.2.2.2.2.2.2.2.2.trans h.visit.term.live
  exact ⟨ret.stack,ret.dest,ret.source,ret.count,ret.index,ret.input,ret.output,ret.inverse,ret.cursor,
    ret.live.trans live.symm⟩

#print axioms AddSite.returned
#print axioms AddSite.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
