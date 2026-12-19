import Proofs.BlsSign.ARMCapacity
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)

theorem ParsedFrame.reported (h : ParsedFrame l msg a s) (r : Report) :
    ParsedFrame l msg a (report r s) := by
  exact ⟨h.data,h.stack,h.message,h.work,h.signature,h.live,h.platform,h.vectors,h.fpsr,h.threadPointer⟩

theorem Decided.short (p : Entry l msg dst base a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (small : ¬l.fits) :
    Exit fast a (report .short (afterGate s)) ∧ Output l a (report .short (afterGate s)) := by
  have x := h.frame.gate.reported .short
  obtain ⟨k,valid,_⟩ := accepted_scalar ok
  refine ⟨x.exit p,?_⟩
  have code : (report .short (afterGate s)).readReg64 .x0 = 1#64 := by
    rfl
  unfold Output
  rw [code]
  exact Answer.insufficient p.inputs.room x.data.frame valid small

#print axioms ParsedFrame.reported
#print axioms Decided.short

end Crypto.BlsSign.ARM64.Stages
