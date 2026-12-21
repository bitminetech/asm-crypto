import Proofs.KzgVerifyCellKzgProofBatch.ARMSumAccess

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

attribute [local irreducible] args located launch result

private theorem callSaved (s : State) (c : Context) :
    let w := Calls.entered call c.base s
    Arrays.Keep s w ∧ w.readReg64 .x28 = s.readReg64 .x28 ∧ w.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]

theorem Site.returned (h : Site c l v p y u i s) :
    (result c s).pc = c.base + 912#64 ∧
    (result c s).sp = (stack u).body := by
  have ret := h.effect.1
  refine ⟨ret.pc.trans h.visit.fields.2.2.2.2,?_⟩
  exact ret.stack.trans h.visit.fields.2.2.2.1

theorem Site.saved (h : Site c l v p y u i s) :
    Arrays.Keep s (result c s) ∧
    (result c s).readReg64 .x27 = BitVec.ofNat 64 i ∧
    (result c s).readReg64 .x28 = (Totals.cell l v h.visit.index).base := by
  have ret := h.effect.1
  obtain ⟨prior,_,_,_,_,_,idx,dst⟩ := h.visit.ready
  have edge : Arrays.Keep (args (located s)) (launch c s) ∧
      (launch c s).readReg64 .x28 = (args (located s)).readReg64 .x28 ∧
      (launch c s).readReg64 .x27 = (args (located s)).readReg64 .x27 := by
    unfold launch
    exact callSaved _ _
  have dest : (result c s).readReg64 .x28 = (launch c s).readReg64 .x28 := by
    unfold result
    exact (FrAdd.ARM64.Quotient.serial_registers (launch c s)).regs 28#5 (by decide)
  refine ⟨(prior.trans edge.1).trans ?_,ret.root.trans (edge.2.2.trans idx),
    dest.trans (edge.2.1.trans dst)⟩
  have live := (prior.trans edge.1).2.2.2.2.2.2.2.2.2.trans h.visit.fetch.live
  exact ⟨ret.stack,ret.dest,ret.source,ret.count,ret.index,ret.input,ret.output,ret.inverse,ret.cursor,
    ret.live.trans live.symm⟩

#print axioms Site.returned
#print axioms Site.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
