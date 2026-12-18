import Proofs.BlsSimpleSwu.ARMSignAdmission
import Proofs.BlsSimpleSwu.ARMNegValue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (CPUProjection InstructionObservation modeled_abi_of_projection)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_mem restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Sgn0.ARM64 (clipped observations FullPath full_path traces_equal stepBound
  inputRegion outputRegion stackRegion finished)
open Crypto.BlsFp2Sgn0.ARM64 renaming coefficient → signCoefficient

variable {base : Address} {s t : State} {y : Bool}

def signResult (base : Address) (origin before : State) (y : Bool) :=
  sign (read (layout base origin) before.mem (signSource y))

structure Signed (base : Address) (origin before current : State) (y : Bool) : Prop extends
    LocalState base origin current ((signSite y).offset + 4) where
  bit : current.mem.read64 (signArea origin y).base = signResult base origin before y
  keep : ∀ p, ¬(childArea origin 320).Contains p → ¬(signArea origin y).Contains p →
    current.mem.cells p = before.mem.cells p

theorem Signed.work (c : Invocation base) (h : Signed base c.cpu s t y) (i : Fin 9) :
    read (layout base c.cpu) t.mem (.work i) = read (layout base c.cpu) s.mem (.work i) := by
  have valid := Operand.valid (layout_valid c) (.work i)
  rw [Operand.area] at valid
  apply congrArg BlsFp2Add.Coefficients.values
  apply read_pair_same valid
  intro q m
  have hit : ((Operand.work i).region (layout base c.cpu)).Contains q := by rw [Operand.area]; exact m
  exact h.keep q
    (fun v => Operand.apart (layout_valid c) (.work i) q ⟨child_inside c 320 (by decide) v,hit⟩)
    (fun v => slot_bit_disjoint c i y q ⟨hit,v⟩)

private theorem sign_value_at (m : Arm64.Memory) (addr : Address) :
    BlsFp2Sgn0.reference (readWords m addr).bytes (readWords m (addr + 48#64)).bytes =
      sign (readFp2 m addr).values := by
  unfold sign
  rw [← bytes_element]
  rfl

private theorem sign_words_view (sc : BorrowScope) (s : State) (addr : Address) :
    readWords (view sc s).mem addr = readWords s.mem addr := by
  simp only [view_mem,readWords,restricted_read64]

theorem lift_sign (c : Invocation base) (p : SignReady base c.cpu s y)
    {a b d e f h : List InstructionObservation} {mid last : State}
    (path : FullPath (clipped (signInvocation c p)) a b d e f h mid last) :
    ∃ out, LinkedExecution (imageAt base) (entered (signSite y) s) (observations a b d e f h) out ∧
      Signed base c.cpu s out y := by
  let entry := entered (signSite y) s
  let child := clipped (signInvocation c p)
  let sc := BlsFp2Sgn0.ARM64.scope (signAt base) entry
  have edge := entered_effect (signSite y) base s p.cursor.pc
  have geo := sign_geometry p
  have result := path.route.result path.original path.linked
  obtain ⟨out, actual, restored, outside⟩ :=
    restore_linked_path path.linked entry (show child.cpu = view sc entry from rfl)
  have run := embed_sign (base := base) actual
  have before : CPUProjection child.cpu = CPUProjection entry := rfl
  have after : CPUProjection (finished last) = CPUProjection out := by rw [restored]; rfl
  have abi := modeled_abi_of_projection entry child.cpu (finished last) out before after result.abi
  have ret := result.returns
  have live := result.running
  rw [restored] at ret live
  have exit : ChildExit (signSite y) s out :=
    ⟨ret, abi.stack, live, congrFun abi.nonvolatile 1, congrFun abi.nonvolatile 2, congrFun abi.nonvolatile 3⟩
  have kept (q : Address) (off : ¬(childArea c.cpu 320).Contains q) (away : ¬(signArea c.cpu y).Contains q) :
      out.mem.cells q = entry.mem.cells q := by
    apply outside
    rintro (spill | dst)
    · apply off; rw [← geo.child]; exact spill
    · apply away; rw [← geo.dst]; exact dst
  have post := LocalState.advance c p.toLocalState exit run (fun q away =>
    kept q (fun hit => away (nonsaved c 1136 320 (by decide) hit))
      (fun hit => away (nonsaved c _ _ (sign_bound y) hit)))
  refine ⟨out,run,post,?_,fun q off away => (kept q off away).trans
    (congrArg (fun m : Arm64.Memory => m.cells q) edge.memory)⟩
  have word := result.value
  change (finished last).mem.read64 (outputRegion entry).base =
    BlsFp2Sgn0.reference (readWords (view sc entry).mem (signCoefficient entry false).base).bytes
      (readWords (view sc entry).mem (signCoefficient entry true).base).bytes at word
  rw [restored, view_mem, restricted_read64, sign_words_view, sign_words_view,
    (sign_coefficients entry).1,(sign_coefficients entry).2, geo.dst,geo.src,edge.memory,
    sign_value_at] at word
  exact word

theorem paired_sign (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : SignReady base a.cpu s y) (hb : SignReady base b.cpu t y) :
    ∃ sa sb ev, ev.length ≤ 3 + stepBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Signed base a.cpu s sa y ∧ Signed base b.cpu t sb y := by
  have ia := (LocalState.call (site := signSite y) ha.toLocalState).1
  have ib := (LocalState.call (site := signSite y) hb.toLocalState).1
  have da := entered_effect (signSite y) base s ha.cursor.pc
  have db := entered_effect (signSite y) base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  let ca := clipped (signInvocation a ha)
  let cb := clipped (signInvocation b hb)
  have bits : (signArea a.cpu y).base = (signArea b.cpu y).base := by
    rw [signArea,signArea,scratch_base,scratch_base,work]
  have pub : BlsFp2Sgn0.ARM64.SamePublic ca cb :=
    ⟨da.stack.trans (pos.trans db.stack.symm),
      (congrArg Region.base (sign_geometry ha).dst).trans
        (bits.trans (congrArg Region.base (sign_geometry hb).dst).symm),
      (congrArg Region.base (sign_geometry ha).src).trans
        ((operand_same same (signSource y)).trans (congrArg Region.base (sign_geometry hb).src).symm),
      da.link.trans db.link.symm⟩
  obtain ⟨_,_,_,_,_,_,_,_,pa⟩ := full_path ca
  obtain ⟨_,_,_,_,_,_,_,_,pb⟩ := full_path cb
  obtain ⟨u,xa,sa⟩ := lift_sign a ha pa
  obtain ⟨v,xb,sb⟩ := lift_sign b hb pb
  rw [← work] at ib
  rw [← traces_equal pub pa pb] at xb
  refine ⟨u,v,_,?_,ia.append xa,ib.append xb,sa,sb⟩
  rw [List.length_append, invoke_events_length]
  cases y <;> exact Nat.add_le_add_left pa.bounded 3

#print axioms Signed.work
#print axioms lift_sign
#print axioms paired_sign

end Crypto.BlsSimpleSwu.ARM64
