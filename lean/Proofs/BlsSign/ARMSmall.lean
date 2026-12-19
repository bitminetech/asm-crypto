import Proofs.BlsSign.ARMHeaderPair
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
open Crypto.BlsSkToPk.ARM64 (secretOut)

theorem Decided.small_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (small : ¬l.fits) (stack : a.sp = b.sp) (link : a.readReg64 .lr = b.readReg64 .lr) :
    ∃ u v e, List.length e ≤ 22 ∧ LinkedExecution (imageAt base) s e u ∧
      LinkedExecution (imageAt base) t e v ∧ Outcome l fast a u ∧ Outcome l fast b v := by
  obtain ⟨e,len,left,right⟩ := h.gate_pair p q k ok ok' stack
  have ps := h.small_pc p ok small
  have pt := k.small_pc q ok' small
  obtain ⟨x,z⟩ := h.short (fast := fast) p ok small
  obtain ⟨y,r⟩ := k.short (fast := fast) q ok' small
  have v := h.frame.gate
  have w := k.frame.gate
  have same : (afterGate s).sp = (afterGate t).sp :=
    v.stack.trans ((congrArg (· - 128#64) stack).trans w.stack.symm)
  have i := report_return .short ps (p.image _ v.view) x
  have j := report_return .short pt (q.image _ w.view) y
  rw [same,link] at i
  refine ⟨_,_,_,?_,left.append i,right.append j,x.outcome z,y.outcome r⟩
  rw [List.length_append]
  change e.length + 9 ≤ 22
  omega

#print axioms Decided.small_pair

end Crypto.BlsSign.ARM64.Stages
