import Proofs.BlsSimpleSwu.X86Exceptional
import Proofs.BlsSimpleSwu.X86Neg
import Proofs.BlsSimpleSwu.X86Scalar

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Mul (Pair product product_reduced add_reduced fromFp2 reduced)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime)
open Crypto.BlsG2Uncompress.X86_64 (NegRoom)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

structure Mapping (fast : Bool) (base : Val) extends Inverting fast base where
  negative : ∀ op : Negation, NegRoom authority (slots fast base op.site cpu)
  addition : ScalarRoom (CallSite.plusOne.target fast base) authority (slots fast base .plusOne cpu)

theorem negB_write (c : Mapping fast base) (h : LocalState base c.cpu s 285)
    (res : NegResult base c.cpu s t .constantB) :
    Wrote base c.cpu s t .negB 4 (Negation.constantB.result c.cpu s) := by
  have g := c.gate.geometry
  refine ⟨⟨res.cursor, ?_, ?_⟩,res.result,res.keep⟩
  · intro p saved
    exact (res.keep p (fun hit => g.saved_child p ⟨hit,saved⟩)
      (fun hit => g.saved_work p ⟨work_inside g.layout_valid 4 hit,saved⟩)).trans (h.saved p saved)
  · intro p out
    exact (res.keep p (fun hit => out (g.child hit))
      (fun hit => out (g.work (work_inside g.layout_valid 4 hit)))).trans (h.frame p out)

def ratio := product (negate (fromFp2 Bprime)) (invert (fromFp2 Aprime))

theorem Decision.regular_start {origin : Cpu} (d : Decision base origin s)
    (nz : special origin = false) : LocalState base origin s 285 := by
  have state := d.toLocalState
  rw [nz] at state
  exact state

theorem negB_ready (c : Mapping fast base) (d : Decision base c.cpu s) (nz : special c.cpu = false) :
    NegReady fast base c.authority c.cpu s .constantB := by
  refine ⟨(d.regular_start nz).cursor,d.toLocalState.preserves c.gate,?_⟩
  rw [Negation.source, coefficient_read c.toInitial d.toLocalState]
  exact encoded_reduced Bprime

structure BeforeInvA (base : Val) (origin current : Cpu) : Prop extends
    InverseReady base origin current .invA where
  scale : value origin current (.work 1) = scaled (parameter origin)
  den : value origin current (.work 3) = denominator (scaled (parameter origin))
  neg : value origin current (.work 4) = negate (fromFp2 Bprime)

theorem before_invA (c : Mapping fast base) (d : Decision base c.cpu s)
    (w : Wrote base c.cpu s t .negB 4 (Negation.constantB.result c.cpu s)) :
    BeforeInvA base c.cpu t := by
  refine ⟨⟨w.toLocalState,?_⟩,(Wrote.other c.gate.geometry w (.work 1) (by decide)).trans d.scale,
    (Wrote.other c.gate.geometry w (.work 3) (by decide)).trans d.value,?_⟩
  · rw [Inversion.lhs,coefficient_read c.toInitial w.toLocalState]; exact encoded_reduced Aprime
  · rw [w.result,Negation.result,Negation.source,coefficient_read c.toInitial d.toLocalState]; rfl

structure BeforeRatio (base : Val) (origin current : Cpu) : Prop extends
    MulReady base origin current .ratio where
  scale : value origin current (.work 1) = scaled (parameter origin)
  den : value origin current (.work 3) = denominator (scaled (parameter origin))
  neg : value origin current (.work 4) = negate (fromFp2 Bprime)
  inv : value origin current (.work 7) = invert (fromFp2 Aprime)

theorem before_ratio (c : Mapping fast base) (h : BeforeInvA base c.cpu s)
    (w : Wrote base c.cpu s t .invA 7 (Inversion.invA.result c.cpu s)) :
    BeforeRatio base c.cpu t := by
  have neg := (Wrote.other c.gate.geometry w (.work 4) (by decide)).trans h.neg
  have inv := w.result
  rw [Inversion.result, Inversion.lhs, coefficient_read c.toInitial h.toLocalState] at inv
  refine ⟨⟨w.toLocalState,?_,?_⟩,(Wrote.other c.gate.geometry w (.work 1) (by decide)).trans h.scale,
    (Wrote.other c.gate.geometry w (.work 3) (by decide)).trans h.den, neg, inv⟩
  · rw [Times.lhs, neg]; exact negate_reduced _
  · rw [Times.rhs, inv]; exact invert_reduced _ (encoded_reduced Aprime)

structure BeforeInvDen (base : Val) (origin current : Cpu) : Prop extends
    InverseReady base origin current .invDen where
  scale : value origin current (.work 1) = scaled (parameter origin)
  den : value origin current (.work 3) = denominator (scaled (parameter origin))
  multiplier : value origin current (.work 8) = ratio

theorem before_invDen (c : Mapping fast base) (h : BeforeRatio base c.cpu s)
    (w : Wrote base c.cpu s t .ratio 8 (Times.ratio.result c.cpu s)) :
    BeforeInvDen base c.cpu t := by
  have den := (Wrote.other c.gate.geometry w (.work 3) (by decide)).trans h.den
  refine ⟨⟨w.toLocalState,?_⟩,(Wrote.other c.gate.geometry w (.work 1) (by decide)).trans h.scale,den,?_⟩
  · rw [Inversion.lhs,den]; exact add_reduced _ _
  · rw [w.result,Times.result,Times.lhs,Times.rhs,h.neg,h.inv,ratio]

structure BeforeOne (base : Val) (origin current : Cpu) : Prop extends
    ScalarReady base origin current where
  scale : value origin current (.work 1) = scaled (parameter origin)
  inv : value origin current (.work 7) = invert (denominator (scaled (parameter origin)))
  multiplier : value origin current (.work 8) = ratio

theorem before_one (c : Mapping fast base) (h : BeforeInvDen base c.cpu s)
    (w : Wrote base c.cpu s t .invDen 7 (Inversion.invDen.result c.cpu s)) :
    BeforeOne base c.cpu t := by
  have inv := w.result
  rw [Inversion.result, Inversion.lhs, h.den] at inv
  refine ⟨⟨w.toLocalState,?_⟩,(Wrote.other c.gate.geometry w (.work 1) (by decide)).trans h.scale,inv,
    (Wrote.other c.gate.geometry w (.work 8) (by decide)).trans h.multiplier⟩
  rw [inv]; exact invert_reduced _ (add_reduced _ _)

theorem increment_reduced (x : Pair) (h : reduced x) : reduced (increment x) := by
  rw [← encode_decode x h, increment_value]
  exact encoded_reduced _

structure BeforeNormalX (base : Val) (origin current : Cpu) : Prop extends
    MulReady base origin current .normalX where
  scale : value origin current (.work 1) = scaled (parameter origin)
  plus : value origin current (.work 7) = increment (invert (denominator (scaled (parameter origin))))
  multiplier : value origin current (.work 8) = ratio

theorem before_normalX (c : Mapping fast base) (h : BeforeOne base c.cpu s)
    (w : Wrote base c.cpu s t .plusOne 7 (scalarResult c.cpu s)) :
    BeforeNormalX base c.cpu t := by
  have val := w.result
  have mul := (Wrote.other c.gate.geometry w (.work 8) (by decide)).trans h.multiplier
  refine ⟨⟨w.toLocalState,?_,?_⟩,(Wrote.other c.gate.geometry w (.work 1) (by decide)).trans h.scale,?_,mul⟩
  · rw [Times.lhs,mul]; exact product_reduced _ _
  · rw [Times.rhs,val]; exact increment_reduced _ h.canonical
  · rw [val,scalarResult,h.inv]

theorem after_normalX (c : Mapping fast base) (h : BeforeNormalX base c.cpu s) (nz : special c.cpu = false)
    (w : Wrote base c.cpu s t .normalX 3 (Times.normalX.result c.cpu s)) :
    Candidate base c.cpu t := by
  refine ⟨w.toLocalState,(Wrote.other c.gate.geometry w (.work 1) (by decide)).trans h.scale,?_⟩
  unfold special at nz
  rw [w.result,Times.result,Times.lhs,Times.rhs,h.multiplier,h.plus,firstX,if_neg (by simp [nz])]
  rfl

def regularBound (fast : Bool) := (4 + 97) + inverseBound fast + mulBound fast + inverseBound fast +
  (4 + BlsFpAdd.X86_64.program.length) + mulBound fast

theorem paired_regular (a b : Mapping fast base) (same : SamePublic a.cpu b.cpu)
    (da : Decision base a.cpu s) (db : Decision base b.cpu t)
    (za : special a.cpu = false) (zb : special b.cpu = false) :
    ∃ ev sa sb, ev.length ≤ regularBound fast ∧
      Path fast base a.authority s ev sa ∧ Path fast base b.authority t ev sb ∧
      Candidate base a.cpu sa ∧ Candidate base b.cpu sb := by
  obtain ⟨_,_,_,n1,pa,pb,xa,xb⟩ := paired_neg a.gate b.gate same (a.negative .constantB) (b.negative .constantB) (negB_ready a da za) (negB_ready b db zb)
  have ia := before_invA a da (negB_write a (da.regular_start za) xa)
  have ib := before_invA b db (negB_write b (db.regular_start zb) xb)
  obtain ⟨_,_,_,n2,qa,qb,ya,yb⟩ := paired_inverse a.gate b.gate same (a.inversions .invA) (b.inversions .invA) ia.toInverseReady ib.toInverseReady
  have ma := before_ratio a ia ya
  have mb := before_ratio b ib yb
  obtain ⟨_,_,_,n3,ra,rb,va,vb⟩ := paired_mul a.gate b.gate same (a.products .ratio) (b.products .ratio) ma.toMulReady mb.toMulReady
  have ja := before_invDen a ma va
  have jb := before_invDen b mb vb
  obtain ⟨_,_,_,n4,ua,ub,wa,wb⟩ := paired_inverse a.gate b.gate same (a.inversions .invDen) (b.inversions .invDen) ja.toInverseReady jb.toInverseReady
  have ka := before_one a ja wa
  have kb := before_one b jb wb
  obtain ⟨_,_,_,n5,fa,fb,sa,sb⟩ := paired_scalar a.gate b.gate same a.addition b.addition ka.toScalarReady kb.toScalarReady
  have la := before_normalX a ka sa
  have lb := before_normalX b kb sb
  obtain ⟨_,_,_,n6,ga,gb,ta,tb⟩ := paired_mul a.gate b.gate same (a.products .normalX) (b.products .normalX) la.toMulReady lb.toMulReady
  refine ⟨_,_,_,?_,((((pa.append qa).append ra).append ua).append fa).append ga,
    ((((pb.append qb).append rb).append ub).append fb).append gb,
    after_normalX a la za ta, after_normalX b lb zb tb⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add n1 n2) n3) n4) n5) n6

def candidateBound (fast : Bool) := decisionSteps fast + max (exceptionalBound fast) (regularBound fast)

theorem paired_candidate (a b : Mapping fast base) (same : SamePublic a.cpu b.cpu) :
    ∃ ev sa sb, ev.length ≤ candidateBound fast ∧
      Path fast base a.authority a.cpu ev sa ∧ Path fast base b.authority b.cpu ev sb ∧
      Candidate base a.cpu sa ∧ Candidate base b.cpu sb := by
  obtain ⟨_,_,_,n,pa,pb,da,db⟩ := paired_decision a.toInitial b.toInitial same
  have eq : special a.cpu = special b.cpu := by rw [special,special,same.value]
  cases za : special a.cpu with
  | true =>
    obtain ⟨_,_,_,m,qa,qb,xa,xb⟩ := paired_exception a.toInverting b.toInverting same da db za (eq.symm.trans za)
    refine ⟨_,_,_,?_,pa.append qa,pb.append qb,xa,xb⟩
    rw [List.length_append]
    exact Nat.add_le_add n (m.trans (Nat.le_max_left _ _))
  | false =>
    obtain ⟨_,_,_,m,qa,qb,xa,xb⟩ := paired_regular a b same da db za (eq.symm.trans za)
    refine ⟨_,_,_,?_,pa.append qa,pb.append qb,xa,xb⟩
    rw [List.length_append]
    exact Nat.add_le_add n (m.trans (Nat.le_max_right _ _))

#print axioms negB_write
#print axioms Decision.regular_start
#print axioms negB_ready
#print axioms before_invA
#print axioms before_ratio
#print axioms before_invDen
#print axioms before_one
#print axioms increment_reduced
#print axioms before_normalX
#print axioms after_normalX
#print axioms paired_regular
#print axioms paired_candidate

end Crypto.BlsSimpleSwu.X86_64
