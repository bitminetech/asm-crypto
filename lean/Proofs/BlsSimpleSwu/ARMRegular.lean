import Proofs.BlsSimpleSwu.ARMRegularStart
import Proofs.BlsSimpleSwu.ARMNeg
import Proofs.BlsSimpleSwu.ARMScalar

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Mul (product_reduced reduced)

variable {base : Address} {s t : State}

theorem increment_reduced (x : Value) (h : reduced x) : reduced (increment x) := by
  rw [← encode_decode x h, increment_value]
  exact encoded_reduced _

structure BeforeNormalX (base : Address) (origin current : State) : Prop extends
    MulReady base origin current .normalX where
  scale : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  plus : read (layout base origin) current.mem (.work 7) = increment (invert (denominator (scaled (parameter origin))))
  multiplier : read (layout base origin) current.mem (.work 8) = ratio

theorem before_normalX (c : Invocation base) (h : BeforeOne base c.cpu s)
    (w : Wrote base c.cpu s t .plusOne 7 (scalarResult base c.cpu s)) :
    BeforeNormalX base c.cpu t := by
  have val := w.value
  have mul := (w.other c (.work 8) (by decide)).trans h.multiplier
  refine ⟨⟨w.toLocalState,?_,?_⟩,(w.other c (.work 1) (by decide)).trans h.scale,?_,mul⟩
  · rw [Times.lhs,mul]; exact product_reduced _ _
  · rw [Times.rhs,val]; exact increment_reduced _ h.canonical
  · rw [val,scalarResult,h.inv]

theorem after_normalX (c : Invocation base) (h : BeforeNormalX base c.cpu s) (nz : special c.cpu = false)
    (w : Wrote base c.cpu s t .normalX 3 (Times.normalX.result base c.cpu s)) :
    Candidate base c.cpu t := by
  refine ⟨w.toLocalState,(w.other c (.work 1) (by decide)).trans h.scale,?_⟩
  unfold special at nz
  rw [w.value,Times.result,Times.lhs,Times.rhs,h.multiplier,h.plus,firstX,if_neg (by simp [nz])]
  rfl

def regularBound := 63 + inverseBound + mulBound + inverseBound + (6 + BlsFpAdd.ARM64.code.length) + mulBound

theorem paired_regular (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (da : Decision base a.cpu s) (db : Decision base b.cpu t)
    (za : special a.cpu = false) (zb : special b.cpu = false) :
    ∃ sa sb ev, ev.length ≤ regularBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Candidate base a.cpu sa ∧ Candidate base b.cpu sb := by
  obtain ⟨_,_,_,n1,pa,pb,xa,xb,_,ca,cb⟩ := paired_neg a b same (negB_ready a da za) (negB_ready b db zb)
  have ia := before_invA a da (negB_write a (da.regular_start za) ca xa)
  have ib := before_invA b db (negB_write b (db.regular_start zb) cb xb)
  obtain ⟨_,_,_,n2,qa,qb,ya,yb⟩ := paired_inverse a b same ia.toInverseReady ib.toInverseReady
  have ma := before_ratio a ia ya
  have mb := before_ratio b ib yb
  obtain ⟨_,_,_,n3,ra,rb,va,vb⟩ := paired_mul a b same ma.toMulReady mb.toMulReady
  have ja := before_invDen a ma va
  have jb := before_invDen b mb vb
  obtain ⟨_,_,_,n4,ua,ub,wa,wb⟩ := paired_inverse a b same ja.toInverseReady jb.toInverseReady
  have ka := before_one a ja wa
  have kb := before_one b jb wb
  obtain ⟨_,_,_,n5,fa,fb,sa,sb⟩ := paired_scalar a b same ka.toScalarReady kb.toScalarReady
  have la := before_normalX a ka sa
  have lb := before_normalX b kb sb
  obtain ⟨_,_,_,n6,ga,gb,ta,tb⟩ := paired_mul a b same la.toMulReady lb.toMulReady
  refine ⟨_,_,_,?_,((((pa.append qa).append ra).append ua).append fa).append ga,
    ((((pb.append qb).append rb).append ub).append fb).append gb,
    after_normalX a la za ta, after_normalX b lb zb tb⟩
  simp only [List.length_append, n3,n5,n6]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add n1 n2) _) n4) _) _

def candidateBound := denominatorSteps + 22 + max exceptionalBound regularBound

theorem paired_candidate (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ sa sb ev, ev.length ≤ candidateBound ∧
      LinkedExecution (imageAt base) a.cpu ev sa ∧ LinkedExecution (imageAt base) b.cpu ev sb ∧
      Candidate base a.cpu sa ∧ Candidate base b.cpu sb := by
  obtain ⟨_,_,_,n,pa,pb,da,db⟩ := paired_decision a b same
  have eq : special a.cpu = special b.cpu := by rw [special,special,same.field]
  cases za : special a.cpu with
  | true =>
    obtain ⟨_,_,_,m,qa,qb,xa,xb⟩ := paired_exception a b same da db za (eq.symm.trans za)
    refine ⟨_,_,_,?_,pa.append qa,pb.append qb,xa,xb⟩
    rw [List.length_append,n]
    exact Nat.add_le_add_left (m.trans (Nat.le_max_left _ _)) _
  | false =>
    obtain ⟨_,_,_,m,qa,qb,xa,xb⟩ := paired_regular a b same da db za (eq.symm.trans za)
    refine ⟨_,_,_,?_,pa.append qa,pb.append qb,xa,xb⟩
    rw [List.length_append,n]
    exact Nat.add_le_add_left (m.trans (Nat.le_max_right _ _)) _

#print axioms increment_reduced
#print axioms before_normalX
#print axioms after_normalX
#print axioms paired_regular
#print axioms paired_candidate

end Crypto.BlsSimpleSwu.ARM64
