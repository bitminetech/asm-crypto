import Proofs.BlsSimpleSwu.RISCVNegAdmission
import Proofs.BlsG2Uncompress.RISCVNegCall

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
open EthLib.Base.ByteOrder (toLE ofLE toLE_ofLE)

theorem bytes_element (x : BlsFp2Add.Coefficients) : x.bytes = element x.values := by
  simp only [element, BlsFp2Add.Coefficients.bytes, BlsFp2Add.Coefficients.values,
    ← BlsFpNeg.ofLE_words, toLE_ofLE]

theorem values_element (x : BlsFp2Add.Coefficients) {y : Value} (h : reduced y)
    (eq : x.bytes = element y) : x.values = y := by
  have r := congrArg (fun a : BlsFp2Add.Element => (ofLE a.c0, ofLE a.c1)) eq
  change (ofLE x.bytes.c0, ofLE x.bytes.c1) = (ofLE (element y).c0, ofLE (element y).c1) at r
  rw [element_bytes y h] at r
  simp only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] at r
  exact r

theorem negate_reduced (x : Value) : reduced (negate x) :=
  ⟨BlsFpNeg.reference_canonical _, BlsFpNeg.reference_canonical _⟩

def Negation.result (op : Negation) (origin current : CPU) :=
  negate (read (layout origin) current.mem op.source)


open Crypto.BlsFp2NegStandard.RISCV64 (observation public_trace)
open Crypto.BlsG2Uncompress.RISCV64 (NegCall neg_length run_neg)
open Crypto.Baseline (Region)

structure NegResult (base : Addr) (origin before after : CPU) (op : Negation) : Prop extends
    ChildExit (entered op.site base before) after where
  value : (readFp2 after.mem (op.dest origin).base).values = op.result origin before
  keep : ∀ p, ¬(layout origin).child.Contains p → ¬(op.dest origin).Contains p →
    after.mem.cells p = (entered op.site base before).mem.cells p

variable {base : Addr} {s t : CPU} {op : Negation}

theorem negB_write (c : Invocation base) (h : LocalState base c.cpu s 168)
    {ev : List (List Access)} (path : Path c.cpu (entered .negB base s) ev t)
    (result : NegResult base c.cpu s t .constantB) :
    Wrote base c.cpu s t .negB 4 (Negation.constantB.result c.cpu s) :=
  LocalState.write c h result.toChildExit path result.value result.keep

theorem embed_neg {origin entry : CPU} {events : List (List Access)}
    (g : NegGeometry origin entry op) (path : BlsFp2NegStandard.RISCV64.Path entry s events t) :
    Trail origin s events t := by
  induction path with
  | nil => exact .wrapper (.nil _)
  | segment i step _ ih =>
    rw [neg_images g] at step
    exact .append (.segment (.negate i) i.verified step) ih

theorem neg_exit (c : Invocation base) (h : NegReady base c.cpu s op)
    (res : NegCall (entered op.site base s) t) : NegResult base c.cpu s t op := by
  let e := entered op.site base s
  have edge := entered_effect op.site base s
  have geo := neg_geometry c h
  have lhs : e.reg 10#5 = op.source.addr (layout c.cpu) := congrArg Region.base geo.src
  have rhs : e.reg 11#5 = (op.dest c.cpu).base := congrArg Region.base geo.dst
  refine ⟨⟨res.pc,res.anchors.stack,res.anchors.input,res.anchors.output,res.anchors.header⟩,?_,?_⟩
  · apply values_element _ (negate_reduced (read (layout c.cpu) s.mem op.source))
    have out := res.value
    change (readFp2 t.mem (e.reg 11#5)).bytes = element
      (BlsFp2NegStandard.reference (readFp2 e.mem (e.reg 10#5)).bytes) at out
    rw [lhs,rhs,show e.mem = s.mem from edge.memory,bytes_element (readFp2 s.mem _)] at out
    exact out
  · intro p off away
    apply res.outside
    rintro (dst|spill)
    · rw [geo.dst] at dst; exact away dst
    · rw [geo.scratch] at spill; exact off (child_inside c 112 (by decide) spill)

theorem paired_neg (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : NegReady base a.cpu s op) (hb : NegReady base b.cpu t op) :
    ∃ ev sa sb, ev.length ≤ 6 + 175 ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      NegResult base a.cpu s sa op ∧ NegResult base b.cpu t sb op ∧
      ∃ trace, Path a.cpu (entered op.site base s) trace sa ∧
        Path b.cpu (entered op.site base t) trace sb := by
  obtain ⟨front,len,left,right⟩ := invoke_paired op.site s t ha.cursor.pc hb.cursor.pc
    (ha.context.wrapper (c := a)) (hb.context.wrapper (c := b))
    (ha.context.executable (c := a)) (hb.context.executable (c := b))
  obtain ⟨x,px,rx⟩ := neg_ready a ha
  obtain ⟨y,py,ry⟩ := neg_ready b hb
  have ga := neg_geometry a ha
  have gb := neg_geometry b hb
  have xa := run_neg x px rx
  have xb := run_neg y py ry
  have dest : (op.dest a.cpu).base = (op.dest b.cpu).base := by
    cases op
    · exact operand_same same (.work 4)
    · exact congrArg (· + 96#64) same.outputAddress
  have ua := entered_effect op.site base s
  have ub := entered_effect op.site base t
  have agree := public_trace x y ⟨ua.pc.trans ub.pc.symm,
    entered_stack (site := op.site) same ha.cursor hb.cursor,ua.link.trans ub.link.symm,
    (congrArg Region.base ga.dst).trans (dest.trans (congrArg Region.base gb.dst).symm),
    (congrArg Region.base ga.src).trans
      ((operand_same same op.source).trans (congrArg Region.base gb.src).symm)⟩
  have l : Path a.cpu _ _ _ := ⟨embed_neg ga xa.path,xa.fixed⟩
  have r : Path b.cpu _ _ _ := ⟨embed_neg gb xb.path,xb.fixed⟩
  rw [← agree] at r
  refine ⟨_,_,_,?_,(wrapper_path a left ha.context).append l,(wrapper_path b right hb.context).append r,
    neg_exit a ha xa,neg_exit b hb xb,_,l,r⟩
  rw [List.length_append,neg_length]
  exact Nat.add_le_add_right len _

#print axioms bytes_element
#print axioms values_element
#print axioms negate_reduced
#print axioms negB_write
#print axioms embed_neg
#print axioms neg_exit
#print axioms paired_neg

end Crypto.BlsSimpleSwu.RISCV64
