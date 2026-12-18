import Proofs.BlsSimpleSwu.ARMRootAdmission

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection modeled_abi_of_projection)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)
open Crypto.BlsFp2Sqrt.ARM64 (clipped whole_pair instructionBound view_fp2 view_input inputValue inputArea outputArea)

variable {base : Address} {s t : State} {second : Bool}

def rootResult (base : Address) (origin current : State) :=
  squareRoot (read (layout base origin) current.mem (.work 4))

structure Rooted (base : Address) (origin before current : State) (second : Bool) : Prop extends
    LocalState base origin current ((rootSite second).offset + 4) where
  other : ∀ a, Operand.work 6 ≠ a → read (layout base origin) current.mem a = read (layout base origin) before.mem a
  root : ∀ y, rootResult base origin before = some y → read (layout base origin) current.mem (.work 6) = y
  status : current.readReg64 .x0 = if (rootResult base origin before).isSome then 0#64 else 10#64

theorem root_input (c : Invocation base) (p : RootReady base c.cpu s second) :
    inputValue (clipped (rootInvocation c p)).cpu = element (read (layout base c.cpu) s.mem (.work 4)) := by
  let entry := entered (rootSite second) s
  have call := entered_effect (rootSite second) base s p.cursor.pc
  have geo := root_geometry p
  have same : inputValue (clipped (rootInvocation c p)).cpu = inputValue entry :=
    view_input (BlsFp2Sqrt.ARM64.scope (sqrtAt base) entry) entry
  rw [same, inputValue, call.memory, geo.src, bytes_element]
  rfl

theorem lift_root (c : Invocation base) (p : RootReady base c.cpu s second) {bare : State}
    {ev : List InstructionObservation}
    (run : LinkedExecution (BlsFp2Sqrt.ARM64.imageAt (sqrtAt base)) (clipped (rootInvocation c p)).cpu ev bare)
    (result : BlsFp2Sqrt.ARM64.Result (clipped (rootInvocation c p)) bare) :
    ∃ out, LinkedExecution (imageAt base) (entered (rootSite second) s) ev out ∧ Rooted base c.cpu s out second := by
  let entry := entered (rootSite second) s
  let child := clipped (rootInvocation c p)
  let sc := BlsFp2Sqrt.ARM64.scope (sqrtAt base) entry
  have call := entered_effect (rootSite second) base s p.cursor.pc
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
  have exit : ChildExit (rootSite second) s out :=
    ⟨ret, abi.stack, live, congrFun abi.nonvolatile 1, congrFun abi.nonvolatile 2, congrFun abi.nonvolatile 3⟩
  have kept (a : Address) (away : ¬((Operand.work 6).region (layout base c.cpu)).Contains a) (off : ¬(childArea c.cpu 1328).Contains a) :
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
    kept a (fun hit => away (nonsaved c 1456 880 (by decide) (work_member c 6 hit)))
      (fun hit => away (nonsaved c 128 1328 (by decide) hit)))
  refine ⟨out, path, ⟨post, ?_, ?_, ?_⟩⟩
  · intro a ne
    apply preserves_read (layout_valid c) ne
    intro q off away
    exact (kept q away (fun m => off (child_inside c 1328 (by decide) m))).trans
      (congrArg (fun m : Arm64.Memory => m.cells q) call.memory)
  · intro y success
    have value := result.value y (by rw [root_input c p]; exact success)
    have toArea : outputArea (clipped (rootInvocation c p)).cpu = (Operand.work 6).region (layout base c.cpu) := geo.dst
    rw [restored, view_fp2, toArea] at value
    exact value
  · have status := result.status
    rw [restored, BlsFp2Sqrt.ARM64.accepted, root_input c p] at status
    exact status

theorem paired_root (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : RootReady base a.cpu s second) (hb : RootReady base b.cpu t second)
    (eq : read (layout base a.cpu) s.mem (.work 4) = read (layout base b.cpu) t.mem (.work 4)) :
    ∃ sa sb ev, ev.length ≤ 3 + instructionBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Rooted base a.cpu s sa second ∧ Rooted base b.cpu t sb second := by
  have ia := (LocalState.call (site := (rootSite second)) ha.toLocalState).1
  have ib := (LocalState.call (site := (rootSite second)) hb.toLocalState).1
  have da := entered_effect (rootSite second) base s ha.cursor.pc
  have db := entered_effect (rootSite second) base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  let ca := clipped (rootInvocation a ha)
  let cb := clipped (rootInvocation b hb)
  have pub : BlsFp2Sqrt.ARM64.SamePublic ca cb := by
    refine ⟨⟨da.stack.trans (pos.trans db.stack.symm), ?_, ?_⟩, da.link.trans db.link.symm, ?_⟩
    · exact (congrArg Region.base (root_geometry ha).src).trans
        ((operand_same same (.work 4)).trans (congrArg Region.base (root_geometry hb).src).symm)
    · exact (congrArg Region.base (root_geometry ha).dst).trans
        ((operand_same same (.work 6)).trans (congrArg Region.base (root_geometry hb).dst).symm)
    · rw [BlsFp2Sqrt.ARM64.accepted, BlsFp2Sqrt.ARM64.accepted, root_input a ha, root_input b hb,eq]
  obtain ⟨_, _, ev, bound, pa, pb, ra, rb⟩ := whole_pair ca cb pub
  obtain ⟨u, xa, sa⟩ := lift_root a ha pa ra
  obtain ⟨v, xb, sb⟩ := lift_root b hb pb rb
  rw [← work] at ib
  refine ⟨u, v, _, ?_, ia.append xa, ib.append xb, sa, sb⟩
  rw [List.length_append, invoke_events_length]
  cases second <;> exact Nat.add_le_add_left bound 3

#print axioms root_input
#print axioms lift_root
#print axioms paired_root

end Crypto.BlsSimpleSwu.ARM64
