import Proofs.BlsG2Uncompress.ARMRootAdmission

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection modeled_abi_of_projection)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)
open Crypto.BlsFp2Sqrt.ARM64 (clipped whole_pair instructionBound view_fp2 view_input inputValue inputArea outputArea)

variable {base : Address} {s t : State} {x : Element}

structure Rooted (base : Address) (origin current : State) (x : Element) : Prop extends
    LocalState base origin current StatusSite.sqrt.offset where
  value : (readFp2 current.mem (xArea origin).base).bytes = x
  valid : BlsG2Neg.ValidCoordinate x
  root : ∀ y, BlsFp2Sqrt.reference (rhs x) = some y →
    (readFp2 current.mem (yArea origin).base).bytes = packed y
  status : current.readReg64 .x0 = if (BlsFp2Sqrt.reference (rhs x)).isSome then 0#64 else 10#64

theorem root_input (c : Invocation base) (p : RhsReady base c.cpu s x) :
    inputValue (clipped (rootInvocation c p)).cpu = rhs x := by
  let entry := entered .sqrt s
  have call := entered_effect .sqrt base s p.cursor.pc
  have geo := root_geometry p
  have same : inputValue (clipped (rootInvocation c p)).cpu = inputValue entry :=
    view_input (BlsFp2Sqrt.ARM64.scope (sqrtAt base) entry) entry
  rw [same, inputValue, call.memory, geo.src, p.radicand]

theorem lift_root (c : Invocation base) (p : RhsReady base c.cpu s x) {bare : State}
    {ev : List InstructionObservation}
    (run : LinkedExecution (BlsFp2Sqrt.ARM64.imageAt (sqrtAt base)) (clipped (rootInvocation c p)).cpu ev bare)
    (result : BlsFp2Sqrt.ARM64.Result (clipped (rootInvocation c p)) bare) :
    ∃ out, LinkedExecution (imageAt base) (entered .sqrt s) ev out ∧ Rooted base c.cpu out x := by
  let entry := entered .sqrt s
  let child := clipped (rootInvocation c p)
  let sc := BlsFp2Sqrt.ARM64.scope (sqrtAt base) entry
  have call := entered_effect .sqrt base s p.cursor.pc
  have geo := root_geometry p
  obtain ⟨out, actual, restored, outside⟩ :=
    restore_linked_path run entry (show child.cpu = view sc entry from rfl)
  have path := embed_sqrt (base := base) actual
  have before : CPUProjection child.cpu = CPUProjection entry := rfl
  have after : CPUProjection bare = CPUProjection out := by rw [restored]; rfl
  have abi := modeled_abi_of_projection entry child.cpu bare out before after result.abi
  have ret := result.returns
  have live := result.live
  rw [restored] at ret live
  have exit : ChildExit .sqrt s out :=
    ⟨ret, abi.stack, live, congrFun abi.nonvolatile 1, congrFun abi.nonvolatile 2, congrFun abi.nonvolatile 3⟩
  have kept (a : Address) (away : ¬(yArea c.cpu).Contains a) (off : ¬(sqrtFrame c.cpu).Contains a) :
      out.mem.cells a = entry.mem.cells a := by
    apply outside
    rintro (dst | spill)
    · apply away
      rw [← geo.dst]
      exact dst
    · apply off
      rw [← geo.scratch]
      exact spill
  have post := LocalState.advance c p.toLocalState exit path (fun a away =>
    kept a (fun hit => away (nonsaved c 1424 96 (by decide) hit))
      (fun hit => away (nonsaved c 0 1328 (by decide) hit)))
  have input : readFp2 out.mem (xArea c.cpu).base = readFp2 s.mem (xArea c.cpu).base := by
    apply read_pair_same (local_valid c 1328 96 (by decide))
    intro a h
    have keep := kept a (fun z => local_disjoint c 1328 96 1424 96 (by decide) (by decide) a ⟨h,z⟩)
      (fun nested => local_disjoint c 0 1328 1328 96 (by decide) (by decide) a ⟨nested,h⟩)
    exact keep.trans (congrArg (fun m : Arm64.Memory => m.cells a) call.memory)
  refine ⟨out, path, ⟨post, (congrArg BlsFp2Add.Coefficients.bytes input).trans p.value, p.valid, ?_, ?_⟩⟩
  · intro y success
    have value := result.value y (by rw [root_input c p]; exact success)
    have toArea : outputArea (clipped (rootInvocation c p)).cpu = yArea c.cpu := geo.dst
    rw [restored, view_fp2, toArea] at value
    exact bytes_of_values value
  · have status := result.status
    rw [restored, BlsFp2Sqrt.ARM64.accepted, root_input c p] at status
    exact status

theorem paired_root (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : RhsReady base a.cpu s x) (hb : RhsReady base b.cpu t x) :
    ∃ sa sb ev, ev.length ≤ 3 + instructionBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Rooted base a.cpu sa x ∧ Rooted base b.cpu sb x := by
  have ia := (LocalState.call (site := .sqrt) ha.toLocalState).1
  have ib := (LocalState.call (site := .sqrt) hb.toLocalState).1
  have da := entered_effect .sqrt base s ha.cursor.pc
  have db := entered_effect .sqrt base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  let ca := clipped (rootInvocation a ha)
  let cb := clipped (rootInvocation b hb)
  have pub : BlsFp2Sqrt.ARM64.SamePublic ca cb := by
    refine ⟨⟨da.stack.trans (pos.trans db.stack.symm), ?_, ?_⟩, da.link.trans db.link.symm, ?_⟩
    · exact da.first.trans ((congrArg (· + 192#64) pos).trans db.first.symm)
    · exact da.second.trans ((congrArg (· + 96#64) pos).trans db.second.symm)
    · rw [BlsFp2Sqrt.ARM64.accepted, BlsFp2Sqrt.ARM64.accepted, root_input a ha, root_input b hb]
  obtain ⟨_, _, ev, bound, pa, pb, ra, rb⟩ := whole_pair ca cb pub
  obtain ⟨u, xa, sa⟩ := lift_root a ha pa ra
  obtain ⟨v, xb, sb⟩ := lift_root b hb pb rb
  rw [← work] at ib
  refine ⟨u, v, _, ?_, ia.append xa, ib.append xb, sa, sb⟩
  rw [List.length_append, invoke_events_length]
  exact Nat.add_le_add_left bound 3

#print axioms root_input
#print axioms lift_root
#print axioms paired_root

end Crypto.BlsG2Uncompress.ARM64
