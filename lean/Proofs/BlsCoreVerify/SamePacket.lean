import Proofs.BlsCoreVerifyPoint.ExactOutput
import Proofs.BlsCoreVerify.Result

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsCoreVerify

open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)
open Crypto.BlsG2Uncompress (Input)

variable {l : Layout} {m n : Arm64.Memory} {a : BlsFpNeg.FieldElement} {sig : Input}

theorem Ready.same (p : Ready l m a sig) (q : Ready l n a sig)
    (x : BlsHashToG2Point.ExactOutput l.hash m) (y : BlsHashToG2Point.ExactOutput l.hash n) :
    packet l m = packet l n := by
  have er := Option.some.inj (p.parsed.symm.trans q.parsed)
  have eq : BlsG2Double.readPoint m l.q = BlsG2Double.readPoint n l.q := x.unique y
  have en : BlsG1Double.readPoint m l.neg = BlsG1Double.readPoint n l.neg := by
    have f := p.negated
    have g := q.negated
    unfold BlsG1Neg.Result at f g
    obtain ⟨u,v,w⟩ := Prod.mk.inj (f.trans g.symm) |>.imp_right Prod.mk.inj
    have z := congrArg (toLE 48) v
    rw [toLE_ofLE,toLE_ofLE] at z
    have result := congr (congr (congrArg BlsG1Neg.Point.mk u) z) w
    exact result
  rw [packet,packet,er,eq,en]

theorem Ready.keep (v : l.Valid) (h : Ready l m a sig)
    (kept : BlsMillerLoop.Unchanged m n l.work) :
    Ready l n a sig ∧ packet l n = packet l m := by
  have g := keep_g1 (p := l.g) (v.slot .generator) (fun i hit => kept i (v.inside .generator i hit))
  have r := keep_g2 (p := l.r) (v.slot .signature) (fun i hit => kept i (v.inside .signature i hit))
  have neg := keep_g1 (p := l.neg) (v.slot .negative) (fun i hit => kept i (v.inside .negative i hit))
  have q := keep_g2 (p := l.q) (v.slot .hash) (fun i hit => kept i (v.inside .hash i hit))
  refine ⟨⟨h.checkedKey,h.valid,?_,g.trans h.generator,?_,?_,?_,?_,?_⟩,?_⟩
  · have hdr := v.inside .header
    rw [Layout.header] at hdr
    exact (BlsPairingCheck.keep_word (fun i hit => kept i (hdr i hit)) v.header_valid).trans h.count
  · rw [r];exact h.parsed
  · rw [r];exact h.member
  · rw [neg];exact h.negated
  · rw [q];exact h.projected
  · exact (h.canonical.holds.preserve (v.slot .hash) (fun i hit => kept i (v.inside .hash i hit))).canonical
  · rw [packet,packet,r,neg,q]

#print axioms Ready.same
#print axioms Ready.keep

end Crypto.BlsCoreVerify
