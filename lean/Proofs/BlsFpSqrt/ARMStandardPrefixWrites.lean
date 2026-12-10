import Proofs.BlsFpSqrt.ARMStandardReadOnly
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameEnterEvents)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem entry_safe {base : Address} (c : Invocation base) {events : List InstructionObservation}
    (walk : Crypto.Poly1305.ARM64.Replay (imageAt base .sqrt) c.cpu enter events (prepared c.cpu)) :
    ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(observedAccessEvent e).writes p := by
  rw [walk.decoded_events, entry_events c]
  intro e hit p output writing
  have fits : ∀ i : Nat, i < 96 → (savedArea c.cpu).Contains ((c.cpu.sp - 96#64) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [← saved_base]
    exact caller_region_contains_offset _ (saved_valid c) i hi
  change e ∈ ([_ , _, _, _, _, _, _] ++ [_, _, _, _, _, _] : List InstructionObservation) at hit
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [observedAccessEvent] at writing
  all_goals try (change ∃ a ∈ ([_, _] : List DataAccess), a.write = true ∧ ∃ i, i < a.bytes ∧ p = a.address + BitVec.ofNat 64 i at writing)
  all_goals simp at writing
  all_goals rcases writing with ⟨i, hi, eq⟩ | ⟨i, hi, eq⟩
  all_goals apply c.stackOutput p ⟨saved_inside c ?_, output⟩
  all_goals rw [eq]
  all_goals try simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  all_goals apply fits
  all_goals omega
end Crypto.BlsFpSqrt.ARM64.Standard
