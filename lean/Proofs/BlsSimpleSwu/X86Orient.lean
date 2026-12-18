import Proofs.BlsSimpleSwu.X86Publish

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

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

variable {x y : Value}

theorem paired_publish (a b : Finishing fast base) (same : SamePublic a.cpu b.cpu)
    (ha : SignedPoint base a.cpu s x y) (hb : SignedPoint base b.cpu t x y) :
    ∃ e u v, e.length = (copyBlock true).length + 3 ∧
      Path fast base a.authority s e u ∧ Path fast base b.authority t e v ∧
      Published base a.cpu u x y (orientOffset (matched a.cpu y)) ∧
      Published base b.cpu v x y (orientOffset (matched b.cpu y)) := by
  have stack := ha.cursor.stack.trans (same.work.trans hb.cursor.stack.symm)
  have dst := ha.cursor.outputPointer.trans (same.outputAddress.trans hb.cursor.outputPointer.symm)
  obtain ⟨events,left,right,da,db,len⟩ := copy_paired fast true s t ha.cursor.pc hb.cursor.pc
    (ha.toLocalState.loaded a.gate) (hb.toLocalState.loaded b.gate)
    a.gate.code b.gate.code ha.cursor.live hb.cursor.live stack dst
    (copy_access a.toCopying ha.cursor true) (copy_access b.toCopying hb.cursor true)
  obtain ⟨ua,sa,ta⟩ := publish a ha da
  obtain ⟨ub,sb,tb⟩ := publish b hb db
  obtain ⟨pa,wa⟩ := compare_sign a ua sa ta
  obtain ⟨pb,wb⟩ := compare_sign b ub sb tb
  rw [← same.work] at pb
  refine ⟨_,_,_,?_,(Path.wrapper left).append pa,(Path.wrapper right).append pb,wa,wb⟩
  rw [List.length_append,len]; rfl

structure Oriented (base : Val) (origin current : Cpu) : Prop extends
    OutputState base origin current 1159 where
  value : reference (parameter origin) = some (readPoint current.mem (output origin).base)

theorem same_sign (c : Finishing fast base) (h : Published base c.cpu s x y 1159) (yes : matched c.cpu y = true) :
    Oriented base c.cpu s := by
  have eq : sign (parameter c.cpu) = sign y := beq_iff_eq.mp yes
  refine ⟨h.toOutputState,?_⟩
  rw [← plan_reference _ c.canonical,h.value,h.point,picked,selectY,if_pos eq]

theorem negY_ready (c : Finishing fast base) (h : Published base c.cpu s x y 1138) :
    NegReady fast base c.authority c.cpu s .rootY := by
  refine ⟨h.cursor,h.toOutputState.preserves c,?_⟩
  rw [Negation.source,h.root]
  exact h.valid

theorem change_y (c : Finishing fast base) (h : Published base c.cpu s x y 1138)
    (w : NegResult base c.cpu s t .rootY) :
    readPoint t.mem (output c.cpu).base = (x,negate y) := by
  have v := c.outputValid
  have g := c.gate.geometry
  have low : readFp2 (byteView t.mem) (regionSlice (output c.cpu) 0 96).base =
      readFp2 (byteView s.mem) (regionSlice (output c.cpu) 0 96).base := by
    have valid := regionSlice_valid _ 0 96 v (by change 96 ≤ 192; decide)
    apply BlsFp6Neg.fp2_bytes_agree _ _ valid
    intro p m
    have same := w.keep p (fun hit => g.outsideOutput p ⟨g.child hit,
      regionSlice_inside _ 0 96 v (by change 96 ≤ 192; decide) p m⟩)
      (fun k => regionSlices_disjoint _ 0 96 96 96 v
        (by decide) (by change 192 ≤ 192; decide) p ⟨m,k⟩)
    simp only [byteView,Arm64.Memory.ofFn,same]
  simp only [regionSlice,BitVec.add_zero] at low
  have high := w.result
  rw [Negation.result,Negation.source,h.root] at high
  apply Prod.ext
  · exact (congrArg BlsFp2Add.Coefficients.values low).trans (congrArg Prod.fst h.point)
  · exact high

theorem after_negY (c : Finishing fast base) (h : Published base c.cpu s x y 1138) (no : matched c.cpu y = false)
    (w : NegResult base c.cpu s t .rootY) : Oriented base c.cpu t := by
  have g := c.gate.geometry
  have keep (p : Val) (off : ¬(layout c.cpu).child.Contains p) (away : ¬(output c.cpu).Contains p) :
      t.mem.read p = s.mem.read p :=
    w.keep p off (fun m => away (regionSlice_inside _ 96 96 c.outputValid (by change 192 ≤ 192; decide) _ m))
  have frame (p : Val) (outside : ¬(frame c.cpu).Contains p) (other : ¬(output c.cpu).Contains p) :
      t.mem.read p = c.cpu.mem.read p :=
    (keep p (fun hit => outside (g.child hit)) other).trans (h.frame p outside other)
  have saved (p : Val) (hit : (saveArea c.cpu).Contains p) : t.mem.read p = (captured c.cpu).mem.read p :=
    (keep p (fun e => g.saved_child p ⟨e,hit⟩) (fun e => g.outsideOutput p ⟨saved_inside g hit,e⟩)).trans (h.saved p hit)
  refine ⟨⟨w.cursor,saved,frame⟩,?_⟩
  have ne : sign (parameter c.cpu) ≠ sign y := by
    intro eq
    rw [matched,eq,beq_self_eq_true] at no
    contradiction
  rw [← plan_reference _ c.canonical,h.value,change_y c h w,picked,selectY,if_neg ne]

theorem paired_orient (a b : Finishing fast base) (same : SamePublic a.cpu b.cpu)
    (ha : Published base a.cpu s x y (orientOffset (matched a.cpu y)))
    (hb : Published base b.cpu t x y (orientOffset (matched b.cpu y))) :
    ∃ ev sa sb, ev.length ≤ 4 + 97 ∧
      Path fast base a.authority s ev sa ∧ Path fast base b.authority t ev sb ∧
      Oriented base a.cpu sa ∧ Oriented base b.cpu sb := by
  have eq : matched a.cpu y = matched b.cpu y := by rw [matched,matched,same.value]
  cases da : matched a.cpu y with
  | true =>
    have db := eq.symm.trans da
    rw [da] at ha
    rw [db] at hb
    exact ⟨[],s,t,by decide,.wrapper (.nil _),.wrapper (.nil _),same_sign a ha da,same_sign b hb db⟩
  | false =>
    have db := eq.symm.trans da
    rw [da] at ha
    rw [db] at hb
    obtain ⟨_,_,_,n,pa,pb,wa,wb⟩ := paired_neg a.gate b.gate same (a.negative .rootY) (b.negative .rootY) (negY_ready a ha) (negY_ready b hb)
    exact ⟨_,_,_,n,pa,pb,after_negY a ha da wa,after_negY b hb db wb⟩

def orientationBound (fast : Bool) := signsBound fast + ((copyBlock true).length + 3) + (4 + 97)

theorem through_orientation (a b : Finishing fast base) (same : SamePublic a.cpu b.cpu)
    (ha : Selected base a.cpu s x y) (hb : Selected base b.cpu t x y) :
    ∃ ev sa sb, ev.length ≤ orientationBound fast ∧
      Path fast base a.authority s ev sa ∧ Path fast base b.authority t ev sb ∧
      Oriented base a.cpu sa ∧ Oriented base b.cpu sb := by
  obtain ⟨_,_,_,n,pa,pb,ua,ub⟩ := through_sign a.toSigning b.toSigning same ha hb
  obtain ⟨_,_,_,m,qa,qb,wa,wb⟩ := paired_publish a b same ua ub
  obtain ⟨_,_,_,j,ra,rb,xa,xb⟩ := paired_orient a b same wa wb
  refine ⟨_,_,_,?_,(pa.append qa).append ra,(pb.append qb).append rb,xa,xb⟩
  rw [List.length_append,List.length_append,m]
  exact Nat.add_le_add (Nat.add_le_add_right n ((copyBlock true).length + 3)) j

#print axioms paired_publish
#print axioms same_sign
#print axioms negY_ready
#print axioms change_y
#print axioms after_negY
#print axioms paired_orient
#print axioms through_orientation

end Crypto.BlsSimpleSwu.X86_64
