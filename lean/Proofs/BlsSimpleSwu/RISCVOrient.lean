import Proofs.BlsSimpleSwu.RISCVPublish

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFp6Neg (readFp2)

variable {base : Addr} {s t : CPU} {x y : Value}

structure Oriented (base : Addr) (origin current : CPU) : Prop extends
    OutputState base origin current 370 where
  value : reference (parameter origin) = some (readPoint current.mem (output origin).base)

theorem same_sign (c : Invocation base) (h : Published base c.cpu s x y 370) (yes : matched c.cpu y = true) :
    Oriented base c.cpu s := by
  have eq : sign (parameter c.cpu) = sign y := beq_iff_eq.mp yes
  refine ⟨h.toOutputState,?_⟩
  rw [← plan_reference _ c.canonical,h.value,h.point,picked,selectY,if_pos eq]

theorem negY_ready (c : Invocation base) (h : Published base c.cpu s x y 360) :
    NegReady base c.cpu s .rootY := by
  refine ⟨h.cursor,h.context,?_⟩
  rw [Negation.source,h.root]
  exact h.valid

theorem change_y (c : Invocation base) (h : Published base c.cpu s x y 360)
    (w : NegResult base c.cpu s t .rootY) :
    readPoint t.mem (output c.cpu).base = (x,negate y) := by
  have edge := entered_effect .negY base s
  have low : readFp2 t.mem (regionSlice (output c.cpu) 0 96).base =
      readFp2 s.mem (regionSlice (output c.cpu) 0 96).base := by
    apply read_pair_same (regionSlice_valid _ 0 96 c.outputWindow.extent (by change 96 ≤ 192; decide))
    intro p m
    exact (w.keep p (fun hit => c.stackOutput p ⟨local_inside c.toResources 0 1552 (by decide) hit,
      Crypto.HMACSHA256.regionSlice_inside _ 0 96 c.outputWindow.extent (by change 96 ≤ 192; decide) p m⟩)
      (fun k => regionSlices_disjoint _ 0 96 96 96 c.outputWindow.extent
      (by decide) (by change 192 ≤ 192; decide) p ⟨m,k⟩)).trans
        (congrArg (fun n : Arm64.Memory => n.cells p) edge.memory)
  simp only [regionSlice,BitVec.add_zero] at low
  have high := w.value
  rw [Negation.result,Negation.source,h.root] at high
  apply Prod.ext
  · exact (congrArg BlsFp2Add.Coefficients.values low).trans (congrArg Prod.fst h.point)
  · exact high

theorem after_negY (c : Invocation base) (h : Published base c.cpu s x y 360) (no : matched c.cpu y = false)
    {ev : List (List Access)} (path : Path c.cpu s ev t)
    (w : NegResult base c.cpu s t .rootY) : Oriented base c.cpu t := by
  have edge := entered_effect .negY base s
  have keep : ∀ p, ¬(layout c.cpu).child.Contains p → ¬(output c.cpu).Contains p →
      t.mem.cells p = s.mem.cells p := fun p off away =>
    (w.keep p off (fun m => away (output_y_inside c m))).trans
      (congrArg (fun n : Arm64.Memory => n.cells p) edge.memory)
  have cur : Cursor base c.cpu t 370 := w.toChildExit.cursor h.cursor
  refine ⟨h.toOutputState.advance c cur path keep,?_⟩
  have ne : sign (parameter c.cpu) ≠ sign y := by
    intro eq
    rw [matched,eq,beq_self_eq_true] at no
    contradiction
  rw [← plan_reference _ c.canonical,h.value,change_y c h w,picked,selectY,if_neg ne]

theorem paired_orient (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Published base a.cpu s x y (orientOffset (matched a.cpu y)))
    (hb : Published base b.cpu t x y (orientOffset (matched b.cpu y))) :
    ∃ ev sa sb, ev.length ≤ 6 + 175 ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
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
    obtain ⟨_,_,_,n,pa,pb,wa,wb,_⟩ := paired_neg a b same (negY_ready a ha) (negY_ready b hb)
    exact ⟨_,_,_,n,pa,pb,after_negY a ha da pa wa,after_negY b hb db pb wb⟩

def orientationBound := signsBound + 150 + (6 + 175)

theorem through_orientation (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Selected base a.cpu s x y) (hb : Selected base b.cpu t x y) :
    ∃ ev sa sb, ev.length ≤ orientationBound ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      Oriented base a.cpu sa ∧ Oriented base b.cpu sb := by
  obtain ⟨_,_,_,n,pa,pb,ua,ub⟩ := through_sign a b same ha hb
  obtain ⟨_,_,_,m,qa,qb,wa,wb⟩ := paired_publish a b same ua ub
  obtain ⟨_,_,_,j,ra,rb,xa,xb⟩ := paired_orient a b same wa wb
  refine ⟨_,_,_,?_,(pa.append qa).append ra,(pb.append qb).append rb,xa,xb⟩
  rw [List.length_append,List.length_append,m]
  exact Nat.add_le_add (Nat.add_le_add_right n 150) j

#print axioms same_sign
#print axioms negY_ready
#print axioms change_y
#print axioms after_negY
#print axioms paired_orient
#print axioms through_orientation

end Crypto.BlsSimpleSwu.RISCV64
