import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerFrame

import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightRegisters

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open EthLib.Cryptography.Bls (Fr)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)
open VerifyBlobKzgProofBatch.ARM64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.ARM64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : State} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : State}

attribute [local irreducible] args tested launch result

open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

private theorem savedIndex {addr : Address} (child : Invocation addr) :
    (out child.cpu).readReg64 .x28 = child.cpu.readReg64 .x28 := by
  have frame : RegisterFrame nativeSaved child.cpu (Crypto.Kzg.FrMul.ARM64.execute child.cpu) :=
    decoded_register_frame nativeSaved Crypto.Kzg.FrMul.ARM64.code child.cpu (by decide +kernel)
  exact frame.regs 28#5 (by decide)

private theorem entered (s : State) (c : Context) :
    let w := Calls.entered call c.base s
    Arrays.Keep s w ∧ w.readReg64 .x28 = s.readReg64 .x28 ∧ w.readReg64 .x27 = s.readReg64 .x27 := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]

theorem Site.saved (h : Site c l v u p x i s) {es : Log} (ran : Run h.child es) :
    Arrays.Keep s (result c s) ∧ (result c s).readReg64 .x28 = s.readReg64 .x28 ∧ (result c s).readReg64 .x27 = s.readReg64 .x27 := by
  have ret := ran.returned
  rw [h.machine] at ret
  have prior := h.visit.ready.1
  have fixed := VerifyBlobKzgProofBatch.ARM64.WeightStage.childRegisters h.child
  rw [h.machine] at fixed
  have edge : Arrays.Keep (args (tested s)) (launch c s) ∧
      (launch c s).readReg64 .x28 = (args (tested s)).readReg64 .x28 ∧
      (launch c s).readReg64 .x27 = (args (tested s)).readReg64 .x27 := by
    unfold launch; exact entered _ _
  obtain ⟨_,_,_,_,_,_,first,second⟩ := args_effect (tested s)
  have test := h.visit.cursor.effect.2.2.2
  have next := savedIndex h.child
  rw [h.machine] at next
  obtain ⟨reg,dest⟩ := fixed
  have live := (prior.trans edge.1).2.2.2.2.2.2.2.2.2.trans h.visit.cursor.live
  unfold result
  refine ⟨(prior.trans edge.1).trans ?_,?_,?_⟩
  · exact ⟨ret.stack,reg.cfg,reg.blobs,reg.keys,reg.proofs,reg.scratch,reg.out,reg.count,reg.index,ret.live.trans live.symm⟩
  · exact next.trans (edge.2.1.trans (second.trans test.1))
  · exact dest.trans (edge.2.2.trans (first.trans test.2))

theorem Site.bank (h : Site c l v u p x i s) {es : Log} (ran : Run h.child es) :
    Bank l v (stack u) p (result c s) :=
  h.visit.cursor.bank.transfer (h.saved ran).1 h.localFrame

#print axioms Site.saved
#print axioms Site.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
