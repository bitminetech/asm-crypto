import Proofs.BlsSimpleSwu.ARMPublish

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFp6Neg (readFp2)

variable {base : Address} {s t : State} {x y : Value}

structure Oriented (base : Address) (origin current : State) : Prop extends
    OutputState base origin current 612 where
  value : reference (parameter origin) = some (readPoint current.mem (output origin).base)

theorem same_sign (c : Invocation base) (h : Published base c.cpu s x y 612) (yes : matched c.cpu y = true) :
    Oriented base c.cpu s := by
  have eq : sign (parameter c.cpu) = sign y := beq_iff_eq.mp yes
  refine ⟨h.toOutputState,?_⟩
  rw [← plan_reference _ c.canonical,h.value,h.point,picked,selectY,if_pos eq]

theorem negY_ready (c : Invocation base) (h : Published base c.cpu s x y 600) :
    NegReady base c.cpu s .rootY := by
  refine ⟨h.cursor,h.context,?_⟩
  rw [Negation.source,h.root]
  exact h.valid

theorem change_y (c : Invocation base) (h : Published base c.cpu s x y 600)
    (w : NegResult base c.cpu s t .rootY) :
    readPoint t.mem (output c.cpu).base = (x,negate y) := by
  have edge := entered_effect .negY base s h.cursor.pc
  have low : readFp2 t.mem (regionSlice (output c.cpu) 0 96).base =
      readFp2 s.mem (regionSlice (output c.cpu) 0 96).base := by
    apply read_pair_same (regionSlice_valid _ 0 96 c.outputValid (by change 96 ≤ 192; decide))
    intro p m
    exact (w.keep p (fun k => regionSlices_disjoint _ 0 96 96 96 c.outputValid
      (by decide) (by change 192 ≤ 192; decide) p ⟨m,k⟩)).trans
        (congrArg (fun n : Arm64.Memory => n.cells p) edge.memory)
  simp only [regionSlice,BitVec.add_zero] at low
  have high := w.value
  rw [Negation.result,Negation.source,h.root] at high
  apply Prod.ext
  · exact (congrArg BlsFp2Add.Coefficients.values low).trans (congrArg Prod.fst h.point)
  · exact high

theorem after_negY (c : Invocation base) (h : Published base c.cpu s x y 600) (no : matched c.cpu y = false)
    {ev : List InstructionObservation} (path : LinkedExecution (imageAt base) s ev t)
    (w : NegResult base c.cpu s t .rootY) : Oriented base c.cpu t := by
  have edge := entered_effect .negY base s h.cursor.pc
  have keep : OutputOnly c.cpu s t := fun p away =>
    (w.keep p (fun m => away (output_y_inside c m))).trans
      (congrArg (fun n : Arm64.Memory => n.cells p) edge.memory)
  have cur : Cursor base c.cpu t 612 :=
    ⟨w.pc.trans edge.link, w.stack.trans (edge.stack.trans h.cursor.stack),
      w.output.trans (edge.output.trans h.cursor.outputPointer),
      w.input.trans (edge.input.trans h.cursor.inputPointer),w.table.trans (edge.table.trans h.cursor.table),w.live⟩
  refine ⟨⟨cur,keep.advance c h.context path,fun p a => (keep.save c p a).trans (h.saved p a),
    fun p a b => (keep p b).trans (h.frame p a b)⟩,?_⟩
  have ne : sign (parameter c.cpu) ≠ sign y := by
    intro eq
    rw [matched,eq,beq_self_eq_true] at no
    contradiction
  rw [← plan_reference _ c.canonical,h.value,change_y c h w,picked,selectY,if_neg ne]

theorem paired_orient (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Published base a.cpu s x y (orientOffset (matched a.cpu y)))
    (hb : Published base b.cpu t x y (orientOffset (matched b.cpu y))) :
    ∃ sa sb ev, ev.length ≤ 63 ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Oriented base a.cpu sa ∧ Oriented base b.cpu sb := by
  have eq : matched a.cpu y = matched b.cpu y := by rw [matched,matched,same.field]
  cases da : matched a.cpu y with
  | true =>
    have db := eq.symm.trans da
    rw [da] at ha
    rw [db] at hb
    exact ⟨s,t,[],by decide,.nil _ ha.cursor.live,.nil _ hb.cursor.live,same_sign a ha da,same_sign b hb db⟩
  | false =>
    have db := eq.symm.trans da
    rw [da] at ha
    rw [db] at hb
    obtain ⟨_,_,_,n,pa,pb,wa,wb,_⟩ := paired_neg a b same (negY_ready a ha) (negY_ready b hb)
    exact ⟨_,_,_,n,pa,pb,after_negY a ha da pa wa,after_negY b hb db pb wb⟩

def orientationBound := signsBound + 30 + 63

theorem through_orientation (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Selected base a.cpu s x y) (hb : Selected base b.cpu t x y) :
    ∃ sa sb ev, ev.length ≤ orientationBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Oriented base a.cpu sa ∧ Oriented base b.cpu sb := by
  obtain ⟨_,_,_,n,pa,pb,ua,ub⟩ := through_sign a b same ha hb
  obtain ⟨_,_,_,m,qa,qb,wa,wb⟩ := paired_publish a b same ua ub
  obtain ⟨_,_,_,j,ra,rb,xa,xb⟩ := paired_orient a b same wa wb
  refine ⟨_,_,_,?_,(pa.append qa).append ra,(pb.append qb).append rb,xa,xb⟩
  rw [List.length_append,List.length_append,m]
  exact Nat.add_le_add (Nat.add_le_add_right n 30) j

#print axioms same_sign
#print axioms negY_ready
#print axioms change_y
#print axioms after_negY
#print axioms paired_orient
#print axioms through_orientation

end Crypto.BlsSimpleSwu.ARM64
