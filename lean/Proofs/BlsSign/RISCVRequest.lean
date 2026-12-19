import Proofs.BlsSign.RISCVMaterials
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)


theorem Decided.request_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (fits : l.fits) (stack : a.reg 2 = b.reg 2) :
    ∃ e, List.length e ≤ 13 ∧ Replay base s e (entered .point base (afterGate s)) ∧
      Replay base t e (entered .point base (afterGate t)) := by
  obtain ⟨e,len,left,right⟩ := h.gate_pair p q k ok ok' stack
  have ps := h.next_pc p ok fits
  have pt := k.next_pc q ok' fits
  have v := h.frame.gate
  have w := k.frame.gate
  obtain ⟨f,n,i,j⟩ := invoke_paired .point _ _ ps pt (p.image _ v.view) (q.image _ w.view)
    (p.code _ v.view) (q.code _ w.view)
  exact ⟨_,by rw [List.length_append];omega,left.append i,right.append j⟩

#print axioms Decided.request_pair

end Crypto.BlsSign.RISCV64.Stages
