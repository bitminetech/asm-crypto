import Proofs.BlsSign.ARMTest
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

theorem ParsedFrame.shorter_iff (p : Entry l msg dst base a) (h : ParsedFrame l msg a s) :
    (capacity s).toNat < (needed s).toNat ↔ ¬l.fits := by
  have i := p.inputs
  have c := i.contents.saved i.room i.msgAway i.dstAway h.data.frame
  unfold capacity needed
  rw [h.message,h.work]
  exact shorter i.room.valid c.capacity c.needed

theorem ParsedFrame.gate (h : ParsedFrame l msg a s) :
    ParsedFrame l msg a (afterGate s) := by
  exact ⟨h.data,h.stack,h.message,h.work,h.signature,h.live,h.platform,h.vectors,h.fpsr,h.threadPointer⟩

theorem Decided.at_gate (h : Decided l msg base a s) (ok : accepted (inputKey l a) = true) :
    s.pc = base + 64#64 := by rw [h.pc,ok];rfl

theorem Decided.small_pc (p : Entry l msg dst base a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (small : ¬l.fits) :
    (afterGate s).pc = base + BitVec.ofNat 64 (Wrapper.reportOffset .short) := by
  simp only [afterGate,if_pos ((h.frame.shorter_iff p).mpr small),h.at_gate ok,BitVec.add_assoc]
  rfl

theorem Decided.next_pc (p : Entry l msg dst base a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (fits : l.fits) :
    (afterGate s).pc = base + BitVec.ofNat 64 CallSite.point.start := by
  have enough := mt (h.frame.shorter_iff p).mp (not_not.mpr fits)
  simp only [afterGate,if_neg enough,h.at_gate ok,BitVec.add_assoc]
  rfl

#print axioms ParsedFrame.shorter_iff
#print axioms ParsedFrame.gate
#print axioms Decided.at_gate
#print axioms Decided.small_pc
#print axioms Decided.next_pc

end Crypto.BlsSign.ARM64.Stages
