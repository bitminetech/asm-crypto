import Proofs.P256PointDouble.RISCVResourceStep

namespace Crypto.P256.PointDouble.RISCV64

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

theorem execute_arithmetic {base : Addr} (s : CPU) (p : Point Montgomery)
    (pc : s.pc = base + 118#64) (work : Resources base s)
    (x : values s 0 = p.x.raw.val) (y : values s 1 = p.y.raw.val) (z : values s 2 = p.z.raw.val)
    (coefficientLoaded : values s 10 = coefficient.raw.val) :
    ∃ t, CallSequence base (List.finRange 34) s t ∧ t.pc = base + 526#64 ∧ Resources base t ∧
      finish (values t) = ⟨(reference p).x.raw.val, (reference p).y.raw.val, (reference p).z.raw.val⟩ := by
  have control : follows (List.finRange 34) 118 526 = true := by decide +kernel
  have table : (List.finRange 34).map operation = schedule := by decide +kernel
  have ready : readsInitialized inputs ((List.finRange 34).map operation) = true := by
    rw [table]
    exact all_reads_initialized
  have canonical : ∀ j ∈ inputs, values s j < prime := by
    intro j present
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl
    · rw [x]; exact p.x.lt
    · rw [y]; exact p.y.lt
    · rw [z]; exact p.z.lt
    · rw [coefficientLoaded]; exact coefficient.lt
  obtain ⟨t, run, exit, updated⟩ := execute_calls (List.finRange 34)
    (show s.pc = base + BitVec.ofNat 64 118 from pc) control work ready canonical
  exact ⟨t, run, exit, updated, linked_schedule p run x y z coefficientLoaded⟩

end Crypto.P256.PointDouble.RISCV64
