import Proofs.P256PointAdd.RISCVResourceStep

namespace Crypto.P256.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants)
open Crypto.P256.PointLoad.RISCV64 (fieldImage)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.ModMul (referenceValue)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def follows : List CallIndex → Nat → Nat → Bool
  | [], start, finish => start == finish
  | i :: rest, start, finish => start == argumentOffset i && follows rest (callOffset i + 4) finish

private theorem reduced (kind : FieldOp) (left right : Nat) : evalResidue kind left right < prime := by
  cases kind with
  | add => exact Nat.mod_lt _ (by decide +kernel)
  | sub => exact Nat.mod_lt _ (by decide +kernel)
  | mul =>
    unfold evalResidue referenceValue
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide +kernel))]
    exact Int.emod_lt_of_pos _ (by decide +kernel)

theorem execute_calls {base : Addr} (indices : List CallIndex) {slots : List Slot}
    {s : CPU} {start finish : Nat}
    (pc : s.pc = base + BitVec.ofNat 64 start)
    (control : follows indices start finish = true) (work : Resources base s)
    (ready : readsInitialized slots (indices.map operation) = true)
    (canonical : ∀ j ∈ slots, values s j < prime) :
    ∃ t, CallSequence base indices s t ∧ t.pc = base + BitVec.ofNat 64 finish ∧ Resources base t := by
  induction indices generalizing s slots start with
  | nil =>
    have offset : start = finish := by simpa [follows] using control
    exact ⟨s, .nil s, offset ▸ pc, work⟩
  | cons i remaining ih =>
    have controlStep : start = argumentOffset i ∧ follows remaining (callOffset i + 4) finish = true := by
      simpa [follows] using control
    have site : s.pc = base + BitVec.ofNat 64 (argumentOffset i) := controlStep.1 ▸ pc
    let kind := (operation i).kind
    let a := entered i s
    have called := entered_effect base i s site
    have readyStep := ready
    simp only [List.map_cons, readsInitialized, Bool.and_eq_true, decide_eq_true_eq] at readyStep
    rcases readyStep with ⟨⟨⟨srcA, srcB⟩, _⟩, tailReady⟩
    have inputs := derive_inputs called work (canonical _ srcA) (canonical _ srcB)
    have code : loaded (fieldImage kind) (branchTarget base i) a := by
      intro off bounded
      have byte := work.child kind off bounded
      change UInt8.ofBitVec (a.mem.read8 _) = _
      rw [called.memory]
      exact byte
    have permits : CodeGrants (fieldImage kind) (branchTarget base i) a :=
      ⟨(work.childExec kind).align, by rw [called.memory]; exact (work.childExec kind).executable⟩
    obtain ⟨parentEvents, bodyEvents, words, startRun, body, output, observed, returns⟩ :=
      linked_field_call i site work.parent work.parentExec code permits (derive_grants called work) inputs
    have future := resources_after called work body output
    have scratch := child_stack called work
    have next : ∀ j ∈ (operation i).dst :: slots, values (performed i s) j < prime := by
      intro j present
      rw [field_step called work.geometry (fun _ => scratch) work.modulus output]
      unfold step
      by_cases hit : j = (operation i).dst
      · subst j
        rw [Function.update_self]
        exact reduced _ _ _
      · rw [Function.update_of_ne hit]
        exact canonical j ((List.mem_cons.mp present).resolve_left hit)
    obtain ⟨out, tailRun, tailPc, tailRes⟩ := ih returns controlStep.2 future tailReady next
    exact ⟨out, .cons called work.geometry (fun _ => scratch) work.modulus startRun body output observed tailRun, tailPc, tailRes⟩

theorem execute_arithmetic {base : Addr} (s : CPU) (first second : Point Montgomery)
    (pc : s.pc = base + 202#64) (work : Resources base s)
    (firstX : values s 0 = first.x.raw.val) (firstY : values s 1 = first.y.raw.val)
    (firstZ : values s 2 = first.z.raw.val) (secondX : values s 3 = second.x.raw.val)
    (secondY : values s 4 = second.y.raw.val) (secondZ : values s 5 = second.z.raw.val)
    (coefficientLoaded : values s 14 = coefficient.raw.val) :
    ∃ t, CallSequence base (List.finRange 43) s t ∧ t.pc = base + 718#64 ∧ Resources base t ∧
      finish (values t) = ⟨(reference first second).x.raw.val, (reference first second).y.raw.val, (reference first second).z.raw.val⟩ := by
  have control : follows (List.finRange 43) 202 718 = true := by decide +kernel
  have table : (List.finRange 43).map operation = schedule := by decide +kernel
  have ready : readsInitialized inputs ((List.finRange 43).map operation) = true := by
    rw [table]
    exact all_reads_initialized
  have canonical : ∀ j ∈ inputs, values s j < prime := by
    intro j present
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [firstX]; exact first.x.lt
    · rw [firstY]; exact first.y.lt
    · rw [firstZ]; exact first.z.lt
    · rw [secondX]; exact second.x.lt
    · rw [secondY]; exact second.y.lt
    · rw [secondZ]; exact second.z.lt
    · rw [coefficientLoaded]; exact coefficient.lt
  obtain ⟨t, run, exit, updated⟩ := execute_calls (List.finRange 43)
    (show s.pc = base + BitVec.ofNat 64 202 from pc) control work ready canonical
  exact ⟨t, run, exit, updated, linked_schedule first second run firstX firstY firstZ secondX secondY secondZ coefficientLoaded⟩

end Crypto.P256.PointAdd.RISCV64
