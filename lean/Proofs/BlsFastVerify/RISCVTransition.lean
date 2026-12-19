import Proofs.BlsFastVerify.RISCVFront
import Proofs.BlsFastVerify.RISCVCompression

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsCoreVerify (publicKey wire)

structure ToEncode (l : Layout) (msg : Input l.hash l.msg) (base : Addr)
    (a s t : CPU) : Prop where
  sent : Sent l msg base a s t .compress
  sum : Aggregated (l.keys.keys (memory a)) (stack a) (memory t) 0

theorem ToEncode.valid (h : ToEncode l msg base a s t) :
    BlsG1Neg.Valid (readPoint (memory t) (stack a).body) :=
  (h.sum.ready rfl).valid

theorem SumDone.toEncode (h : SumDone l msg base a u) (p : Entry l msg dst base a)
    (ok : u.reg 10#5 = 0) (mem : memory s = memory u)
    (send : Sent l msg base a s t .compress) : ToEncode l msg base a s t := by
  have q := h.result
  rw [ok,← mem] at q
  exact ⟨send,q.transfer p.inputs send.localSame⟩

theorem ToEncode.next (h : ToEncode l msg base a s t) (p : Entry l msg dst base a)
    (wrote : Encoded (stack a) (memory t) (memory u))
    (child : Child (stack a) 1600 (encoded (stack a)) (memory t) (memory u))
    (back : Active l msg (stack a) u ∧ u.pc = base + BitVec.ofNat 64 CallSite.core.start ∧
      u.reg 22#5 = (stack a).body + 192#64) : AtCore l msg base a u := by
  have key : CanonicalKey l (stack a) (l.keys.keys (memory a)) (memory u) := h.sum.encode rfl wrote
  have fit : 1600 ≤ (stack a).depth := by change 1600 ≤ 4080; decide
  have tr := child.trail p.inputs fit p.inputs.encoded_inside
  exact ⟨⟨back.1,back.2.1,h.sent.trail.trans tr⟩,back.2.2,key,key.verdict_eq⟩

theorem Sent.worker_same {s' t' : CPU}
    (h : Sent l msg base a s t .core) (q : Sent l msg base b s' t' .core)
    (p : Entry l msg dst base a) (r : Entry l msg dst base b)
    (c : AtCore l msg base a s) (d : AtCore l msg base b s')
    (stackEq : stack a = stack b)
    (keys : l.keys.keys (memory a) = l.keys.keys (memory b))
    (sig : wire (l.core (stack a)) (memory a) = wire (l.core (stack b)) (memory b)) :
    BlsCoreVerify.RISCV64.Stages.Same (l.core (stack a)) t t' := by
  have left := h.key p c
  have right := q.key r d
  have g := q.landed
  have kept := r.inputs.wire_eq (q.effect r)
  rw [← stackEq,← keys] at right
  rw [← stackEq] at g kept sig
  exact h.landed.worker_same g (left.same right) ((p.inputs.wire_eq (h.effect p)).trans (sig.trans kept.symm))

#print axioms ToEncode.valid
#print axioms SumDone.toEncode
#print axioms ToEncode.next
#print axioms Sent.worker_same

end Crypto.BlsFastVerify.RISCV64.Stages
