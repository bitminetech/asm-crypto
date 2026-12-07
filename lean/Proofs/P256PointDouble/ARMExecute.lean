import Proofs.P256PointDouble.ARMResources
import Proofs.P256PointDouble.ARMSchedule

namespace Crypto.P256.PointDouble.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.ModMul (referenceValue)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def follows : List CallIndex → Nat → Nat → Bool
  | [], start, finish => start == finish
  | i :: tail, start, finish => start == argumentOffset i && follows tail (callOffset i + 4) finish

private theorem residue_bound (kind : FieldOp) (left right : Nat) : evalResidue kind left right < prime := by
  cases kind with
  | add => exact Nat.mod_lt _ (by decide +kernel)
  | sub => exact Nat.mod_lt _ (by decide +kernel)
  | mul =>
    unfold evalResidue referenceValue
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide +kernel))]
    exact Int.emod_lt_of_pos _ (by decide +kernel)

theorem execute_calls {base : BitVec 64} (indices : List CallIndex) {slots : List Slot}
    {s : State} {start finish : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 start)
    (control : follows indices start finish = true)
    (resources : Resources base s)
    (ready : readsInitialized slots (indices.map operation) = true)
    (canonical : ∀ j ∈ slots, values s j < prime) :
    ∃ t events, CallSequence base indices s events t ∧
      LinkedExecution (imageAt base) s events t ∧
      t.pc = base + BitVec.ofNat 64 finish ∧ Resources base t ∧ events.length ≤ 223 * indices.length := by
  induction indices generalizing s slots start with
  | nil =>
    have offset : start = finish := by simpa [follows] using control
    exact ⟨s, [], .nil s, .nil _ resources.active, offset ▸ pc, resources, by simp⟩
  | cons i remaining ih =>
    have shapes : start = argumentOffset i ∧ follows remaining (callOffset i + 4) finish = true := by
      simpa [follows] using control
    have callPc : s.pc = base + BitVec.ofNat 64 (argumentOffset i) := shapes.1 ▸ pc
    have admissible := ready
    simp only [List.map_cons, readsInitialized, Bool.and_eq_true, decide_eq_true_eq] at admissible
    rcases admissible with ⟨⟨⟨leftMember, rightMember⟩, _⟩, nextReady⟩
    have left := canonical _ leftMember
    have right := canonical _ rightMember
    have permission := call_resources i s resources right
    obtain ⟨words, actual, result, workBound⟩ := linked_field_call i s callPc resources.active (resources.loaded .parent)
      (resources.loaded (.field (operation i).kind)) permission
      (by simpa only [resources.modulus, values] using left)
      (by simpa only [resources.modulus, values] using right)
    have nextResources := resources_after resources actual result
    have nextCanonical : ∀ j ∈ (operation i).dst :: slots, values (performed i s) j < prime := by
      intro slot member
      rw [field_step resources.geometry resources.modulus result]
      unfold step
      by_cases hit : slot = (operation i).dst
      · subst slot
        rw [Function.update_self]
        exact residue_bound _ _ _
      · rw [Function.update_of_ne hit]
        exact canonical slot ((List.mem_cons.mp member).resolve_left hit)
    obtain ⟨t, events, sequence, rest, returns, grants, tailBound⟩ :=
      ih result.pc shapes.2 nextResources nextReady nextCanonical
    refine ⟨t, fieldEvents i s ++ events, .cons resources.geometry resources.modulus actual result sequence,
      actual.append rest, returns, grants, ?_⟩
    simp only [List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- From the copied coordinates and the caller's local frame permissions,
    execute all 34 linked ARM64 field calls and obtain the EthLib results. -/
theorem execute_arithmetic {base : BitVec 64} (s : State) (p : Point Montgomery)
    (pc : s.pc = base + 116#64) (work : Resources base s)
    (x : values s 0 = p.x.raw.val) (y : values s 1 = p.y.raw.val) (z : values s 2 = p.z.raw.val)
    (coefficientLoaded : values s 10 = coefficient.raw.val) :
    ∃ t events, CallSequence base (List.finRange 34) s events t ∧
      LinkedExecution (imageAt base) s events t ∧ t.pc = base + 796#64 ∧ Resources base t ∧
      finish (values t) = ⟨(reference p).x.raw.val, (reference p).y.raw.val, (reference p).z.raw.val⟩ ∧
      events.length ≤ 7582 := by
  have control : follows (List.finRange 34) 116 796 = true := by decide +kernel
  have table : (List.finRange 34).map operation = schedule := by decide +kernel
  have ready : readsInitialized inputs ((List.finRange 34).map operation) = true := by
    rw [table]
    exact all_reads_initialized
  have canonical : ∀ j ∈ inputs, values s j < prime := by
    intro j member
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [x]; exact p.x.lt
    · rw [y]; exact p.y.lt
    · rw [z]; exact p.z.lt
    · rw [coefficientLoaded]; exact coefficient.lt
  obtain ⟨t, events, sequence, run, exit, resources, count⟩ :=
    execute_calls (List.finRange 34) (show s.pc = base + BitVec.ofNat 64 116 from pc)
      control work ready canonical
  exact ⟨t, events, sequence, run, exit, resources, linked_schedule base p sequence x y z coefficientLoaded, count⟩

end Crypto.P256.PointDouble.ARM64
