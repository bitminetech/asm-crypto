import Proofs.BlsSign.ARMInvalid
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

theorem Decided.gate_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (stack : a.sp = b.sp) :
    ∃ e, List.length e ≤ 6 ∧ LinkedExecution (imageAt base) s e (afterGate s) ∧
      LinkedExecution (imageAt base) t e (afterGate t) := by
  have ps := h.at_gate ok
  have pt := k.at_gate ok'
  have v := h.frame
  have w := k.frame
  have i := Wrapper.header_linked s ps v.live (p.image _ v.view) (v.header p)
  have j := Wrapper.header_linked t pt w.live (q.image _ w.view) (w.header q)
  have pos : (afterGate s).pc = (afterGate t).pc := by
    by_cases fits : l.fits
    · exact (h.next_pc p ok fits).trans (k.next_pc q ok' fits).symm
    · exact (h.small_pc p ok fits).trans (k.small_pc q ok' fits).symm
  have eq : Wrapper.headerEvents s = Wrapper.headerEvents t := by
    rw [Wrapper.headerEvents,Wrapper.headerEvents,pos,ps,pt,v.stack,w.stack,stack,
      v.message,w.message,v.work,w.work]
  rw [eq] at i
  exact ⟨_,Nat.le_refl _,i,j⟩

#print axioms Decided.gate_pair

end Crypto.BlsSign.ARM64.Stages
