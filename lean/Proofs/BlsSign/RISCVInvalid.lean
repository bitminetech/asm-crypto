import Proofs.BlsSign.RISCVChoice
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
theorem Entry.restore_read (p : Entry l msg dst base a) (x : Exit a s) (v : View l a s) :
    ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 32 slot) .double).permitted s.mem = true := by
  rw [x.stack]
  exact fun slot hit => retained_access v.access _ (p.restore slot hit)

theorem Entry.back_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Exit a s) (y : Exit b t) (v : View l a s) (w : View l b t)
    (ps : s.pc = base + BitVec.ofNat 64 (Wrapper.returnOffset .ok))
    (pt : t.pc = base + BitVec.ofNat 64 (Wrapper.returnOffset .ok))
    (stack : a.reg 2 = b.reg 2) :
    ∃ e, List.length e ≤ 15 ∧ Replay base s e (returned s) ∧
      Replay base t e (returned t) := by
  have same : s.reg 2 = t.reg 2 := x.stack.trans
    ((congrArg (· - 144#64) stack).trans y.stack.symm)
  obtain ⟨e,n,i,j⟩ := Wrapper.finish_paired .ok s t ps pt same
    (p.image _ v) (q.image _ w) (p.code _ v) (q.code _ w)
    (p.restore_read x v) (q.restore_read y w)
  exact ⟨e,n.le,i,j⟩

theorem Decided.invalid_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (bad : accepted (inputKey l a) = false) (bad' : accepted (inputKey l b) = false)
    (stack : a.reg 2 = b.reg 2) :
    ∃ u v e, List.length e ≤ 15 ∧ Replay base s e u ∧
      Replay base t e v ∧ Outcome l a u ∧ Outcome l b v := by
  obtain ⟨ps,x,z⟩ := h.reject p bad
  obtain ⟨pt,y,r⟩ := k.reject q bad'
  obtain ⟨e,n,i,j⟩ := p.back_pair q x y h.frame.view k.frame.view ps pt stack
  exact ⟨_,_,e,n,i,j,x.outcome z p.aligned,y.outcome r q.aligned⟩

#print axioms Entry.restore_read
#print axioms Entry.back_pair
#print axioms Decided.invalid_pair

end Crypto.BlsSign.RISCV64.Stages
