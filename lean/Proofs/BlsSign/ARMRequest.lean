import Proofs.BlsSign.ARMMaterials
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

theorem Decided.to_worker (p : Entry l msg dst base a) (h : Decided l msg base a s)
    (ok : accepted (inputKey l a) = true) (fits : l.fits) :
    Entered .point base (afterGate s) (entered .point (afterGate s)) :=
  entered_effect .point base _ (h.next_pc p ok fits)

theorem Decided.request_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (fits : l.fits) (stack : a.sp = b.sp) :
    ∃ e, List.length e ≤ 13 ∧ LinkedExecution (imageAt base) s e (entered .point (afterGate s)) ∧
      LinkedExecution (imageAt base) t e (entered .point (afterGate t)) := by
  obtain ⟨e,len,left,right⟩ := h.gate_pair p q k ok ok' stack
  have ps := h.next_pc p ok fits
  have pt := k.next_pc q ok' fits
  have v := h.frame.gate
  have w := k.frame.gate
  have same : (afterGate s).sp = (afterGate t).sp :=
    v.stack.trans ((congrArg (· - 128#64) stack).trans w.stack.symm)
  obtain ⟨f,n,i,j⟩ := invoke_paired .point ps pt v.live w.live same (p.image _ v.view) (q.image _ w.view)
  exact ⟨_,by rw [List.length_append];omega,left.append i,right.append j⟩

#print axioms Decided.to_worker
#print axioms Decided.request_pair

end Crypto.BlsSign.ARM64.Stages
