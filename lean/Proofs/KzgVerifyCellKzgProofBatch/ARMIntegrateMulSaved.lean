import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateMul

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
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

open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] product mulEntry

open VerifyBlobKzgProofBatch.ARM64.Multiply (out)
attribute [local irreducible] multiplied mulBase

open private Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers.savedIndex from Proofs.KzgVerifyCellKzgProofBatch.ARMPowerRegisters
open Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers (savedIndex)

private theorem mul_regs (s : State) (c : Context) :
    let w := Calls.entered (call .mul) c.base s
    Arrays.Keep s w ∧ w.readReg64 .x28 = s.readReg64 .x28 ∧ w.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]

theorem MulSite.saved (h : MulSite c l v p y es u i j sum coeff s)
    {log : Events} (ran : VerifyBlobKzgProofBatch.ARM64.Multiply.Run h.child log) :
    Arrays.Keep s (multiplied c s) ∧
    (multiplied c s).readReg64 .x27 = BitVec.ofNat 64 i ∧
    (multiplied c s).readReg64 .x28 = (Accumulator.area l v).base := by
  have ret := ran.returned
  rw [h.machine] at ret
  have prior := h.factor.ready.1
  have fixed := VerifyBlobKzgProofBatch.ARM64.WeightStage.childRegisters h.child
  rw [h.machine] at fixed
  have edge : Arrays.Keep (product s) (mulEntry c s) ∧
      (mulEntry c s).readReg64 .x28 = (product s).readReg64 .x28 ∧
      (mulEntry c s).readReg64 .x27 = (product s).readReg64 .x27 := by
    unfold mulEntry launch
    exact mul_regs _ _
  obtain ⟨_,_,_,_,_,_,first,second⟩ := h.factor.ready
  have next := savedIndex h.child
  rw [h.machine] at next
  obtain ⟨reg,dest⟩ := fixed
  have live := (prior.trans edge.1).2.2.2.2.2.2.2.2.2.trans h.factor.tick.live
  unfold multiplied
  refine ⟨(prior.trans edge.1).trans ?_,?_,?_⟩
  · exact ⟨ret.stack,reg.cfg,reg.blobs,reg.keys,reg.proofs,reg.scratch,reg.out,reg.count,reg.index,ret.live.trans live.symm⟩
  · exact dest.trans (edge.2.2.trans first)
  · exact next.trans (edge.2.1.trans second)

#print axioms MulSite.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
