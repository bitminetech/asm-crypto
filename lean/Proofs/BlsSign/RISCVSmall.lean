import Proofs.BlsSign.RISCVHeaderPair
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

theorem Decided.small_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (small : ¬l.fits) (stack : a.reg 2 = b.reg 2) :
    ∃ u v e, List.length e ≤ 22 ∧ Replay base s e u ∧
      Replay base t e v ∧ Outcome l a u ∧ Outcome l b v := by
  obtain ⟨e,len,left,right⟩ := h.gate_pair p q k ok ok' stack
  have ps := h.small_pc p ok small
  have pt := k.small_pc q ok' small
  obtain ⟨x,z⟩ := h.short p ok small
  obtain ⟨y,r⟩ := k.short q ok' small
  have v := h.frame.gate
  have w := k.frame.gate
  have same : (afterGate s).reg 2 = (afterGate t).reg 2 :=
    v.stack.trans ((congrArg (· - 144#64) stack).trans w.stack.symm)
  have reads {a s : CPU} (p : Entry l msg dst base a) (v : ParsedFrame l msg a s) :
      ∀ slot ∈ frameSlots, (Access.read (s.reg 2 + savedOffset 32 slot) .double).permitted s.mem = true := by
    rw [v.stack]
    exact fun slot hit => retained_access v.data.frame.access _ (p.restore slot hit)
  obtain ⟨f,n,i,j⟩ := report_return .short ps pt same (p.image _ v.view) (q.image _ w.view)
    (p.code _ v.view) (q.code _ w.view) (reads p v) (reads q w)
  exact ⟨_,_,_,by rw [List.length_append,n];omega,left.append i,right.append j,
    x.outcome z p.aligned,y.outcome r q.aligned⟩

#print axioms Decided.small_pair

end Crypto.BlsSign.RISCV64.Stages
