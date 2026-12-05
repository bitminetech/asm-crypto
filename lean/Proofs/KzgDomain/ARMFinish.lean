import Proofs.KzgDomain.ARMSecond

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent codeLoaded_of_cells caller_region_contains_offset caller_region_read runDecoded)
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution replay_linked)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister decodedEvents writeWords_word read64_eq_of_cells writeWords_canRead)
open Crypto.Kzg.FrInverse.ARM64 (Restoration restore_effect)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)

variable {base : Word} {s entry middle after callEntry : State} {c : Invocation base s}
variable {env : BorrowEnvironment (scope base s) (fun _ => True)}
variable {firstObs rootObs callObs reverseObs : List InstructionObservation}

theorem SecondCall.keeps {ready : BeforeReversal base s middle} {tick : Nat}
    (done : SecondCall c ready env tick callObs reverseObs callEntry after)
    (p : Word) (held : (scope base s).protected p) (outside : ¬(table s).Contains p) :
    after.mem.cells p = middle.mem.cells p := by
  have noWrite : ∀ e ∈ reverseObs, ¬(observedAccessEvent e).writes p := by
    intro e hit writes
    apply outside
    have ranged := (done.reverseAccess e hit).2.1 p writes
    rwa [reversal_parent_scope c ready] at ranged
  exact (reversal_frame done.reverse p held noWrite).trans (done.cells p held).symm

theorem FirstCall.saved {p : Word}
    (done : FirstCall c env firstObs rootObs entry middle) (inside : (savedArea s).Contains p) :
    middle.mem.cells p = (frameMem s 96).cells p := by
  have held : (scope base s).protected p := .inr (.inl (c.saved_inside p inside))
  have separate : (regionSlice (frame s) 0 320).Disjoint (savedArea s) :=
    regionSlices_disjoint (frame s) 0 320 320 96 c.frame_valid (by decide)
      (by change 320 + 96 ≤ 416; decide)
  have outside : ¬(rootsScope base s).exclusive p := by
    rintro (stack | output)
    · rw [roots_stack (roots_entry_registers base s).2.1] at stack
      exact separate p ⟨stack, inside⟩
    · exact c.stackTable p ⟨c.saved_inside p inside, c.roots_table ▸ output⟩
  rw [← (roots_entry_registers base s).2.2.2.2.2.2.2]
  exact (done.root.keeps p held outside).trans (done.cells p held).symm

theorem restoration
    (first : FirstCall c env firstObs rootObs entry middle)
    (second : SecondCall c first.before_reversal env (firstObs ++ rootObs).length callObs reverseObs callEntry after) :
    Restoration s after := by
  have nativeStack := (reversal_entry_args base middle).2.1.trans first.before_reversal.stack
  have stack : after.sp = localStack s := second.result.stack.trans nativeStack
  have copied (p : Word) (saved : (savedArea s).Contains p) : after.mem.cells p = (frameMem s 96).cells p :=
    (second.keeps p (.inr (.inl (c.saved_inside p saved))) (fun hit => c.stackTable p ⟨c.saved_inside p saved, hit⟩)).trans
      (first.saved saved)
  have slots (p : Word) (saved : (savedArea s).Contains p) : after.mem.canRead p 1 = true :=
    (read_byte_of_cell (copied p saved)).trans
      (writeWords_canRead s.mem _ _ 12 p 1 (c.stackRead p (c.saved_inside p saved)))
  have valid := c.saved_valid
  have aligned : after.spAligned = true := by
    simp [State.spAligned, stack, Crypto.Kzg.RootsOfUnity.ARM64.aligned_mask (local_aligned c)]
  refine ⟨stack, aligned, ?_, ?_⟩
  · intro i
    rw [stack, ← saved_base]
    exact caller_region_read _ _ valid slots _ 8 (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    rw [stack, ← saved_base]
    have read : after.mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem s 96).read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copied _ (caller_region_contains_offset _ valid _ (by
        change 8 * i.val + j.val < 96
        have := i.isLt
        have := j.isLt
        omega))
    rw [read, saved_base]
    exact writeWords_word s.mem _ _ _ i.val i.isLt (by decide)

theorem finished_path {start : State}
    (ready : Restoration s start) (pc : start.pc = base + 0x38#64) (live : start.status = .Running)
    (loaded : (imageAt base .domain).CodeLoaded start.mem) :
    ∃ obs, obs.length = 7 ∧ LinkedExecution (imageAt base) start obs (runDecoded finishCode start) ∧
      obs = decodedEvents finishCode start := by
  have effects := restore_effect ready
  have running : (runDecoded finishCode start).status = .Running := effects.2.2.2.1.trans live
  have checked := fragments.2.2.2.2
  obtain ⟨obs, replay⟩ := fragment_replay checked pc loaded running
  exact ⟨obs, replay.event_count.trans rfl,
    replay_linked (imageAt := imageAt base) (routine := Code.domain) replay (checkStraightLine_permitted checked),
    replay.decoded_events⟩

end Crypto.Kzg.Domain.ARM64
