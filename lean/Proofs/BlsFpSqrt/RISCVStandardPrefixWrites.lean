import Proofs.BlsFpSqrt.RISCVStandardReadOnly
namespace Crypto.BlsFpSqrt.RISCV64.Standard
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Op Replay observations execute)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots enterCode)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem observations_read_only (ops : List Op) (s : CPU)
    (okay : ∀ op ∈ ops, readOnly op) :
    ∀ e ∈ observations ops s, ∀ a ∈ e, ∀ p, ¬(memoryEvent a).writes p := by
  induction ops generalizing s with
  | nil => simp [observations]
  | cons op tail ih =>
    intro e hit a member p wrote
    change e ∈ op.accesses s :: observations tail (op.step s) at hit
    rcases List.mem_cons.mp hit with rfl | later
    · have good := List.all_eq_true.mp (okay op List.mem_cons_self s) a member
      cases a <;> simp [memoryEvent, isWrite] at good wrote
    · exact ih _ (fun i h => okay i (List.mem_cons_of_mem _ h)) e later a member p wrote

private theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [observations, List.cons_append, ih, execute, List.foldl_cons]

private theorem arguments_read_only : ∀ op ∈ arguments ++ [call 0], readOnly op := by
  intro op member s
  simp [arguments, call] at member
  repeat' (first | subst op | rcases member with member | member)
  all_goals simp_all [Crypto.Poly1305.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, isWrite]

private theorem slots_safe {base : Addr} (c : Invocation base) (slots : List FrameSlot) (s : CPU)
    (inside : ∀ slot ∈ slots, slot ∈ frameSlots) (stack : s.reg 2#5 = (spillArea c.cpu).base) :
    ∀ e ∈ observations (slots.map spill) s, ∀ a ∈ e, ∀ p,
      (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p := by
  induction slots generalizing s with
  | nil => simp [observations]
  | cons slot tail ih =>
    intro e hit a member p output wrote
    change e ∈ (spill slot).accesses s :: observations (tail.map spill) ((spill slot).step s) at hit
    rcases List.mem_cons.mp hit with rfl | later
    · rw [spill_access] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact wrote
      · obtain ⟨i, fit, equal⟩ := wrote
        change p = (s.reg 2#5 + BitVec.ofNat 64 (96 + 8 * slot.index)) + BitVec.ofNat 64 i at equal
        have slotsize := slot_fits slot (inside slot List.mem_cons_self)
        have extent := regionSlice_valid (frame c.cpu) 1008 208 c.frame_valid (by change 1008 + 208 ≤ 1216; decide)
        have hit : (spillArea c.cpu).Contains p := by
          rw [equal, stack, BitVec.add_assoc, ← BitVec.ofNat_add]
          apply caller_region_contains_offset _ extent
          change 96 + 8 * slot.index + i < 208
          change i < 8 at fit
          omega
        exact c.stackOutput p ⟨regionSlice_inside _ _ _ c.frame_valid (by change 1008 + 208 ≤ 1216; decide) p hit, output⟩
    · exact ih _ (fun x h => inside x (List.mem_cons_of_mem _ h)) ((spill_sp slot s).trans stack)
        e later a member p output wrote

theorem prefix_safe {base : Addr} (c : Invocation base) {events : List (List Access)}
    (walk : Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) events (powerEntry base c.cpu)) :
    ∀ e ∈ events, ∀ a ∈ e, ∀ p, (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p := by
  rw [walk.observations_eq]
  have shape : entry ++ [call 0] = [reserve] ++ ((frameSlots.map spill) ++ (arguments ++ [call 0])) := by
    rw [entry, prologue_shape]
    simp [List.append_assoc]
  rw [shape, observations_append, observations_append]
  intro e hit a member p output wrote
  rcases List.mem_append.mp hit with front | rest
  · have safe := observations_read_only [reserve] c.cpu (by
      intro op h s
      simp [reserve] at h
      subst op
      simp [reserve, Crypto.Poly1305.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, isWrite])
    exact safe e front a member p wrote
  · rcases List.mem_append.mp rest with spillHit | later
    · apply slots_safe c frameSlots (execute [reserve] c.cpu) (fun _ h => h) ?_ e spillHit a member p output wrote
      change (reserve.step c.cpu).reg 2#5 = _
      rw [reserve_sp, spill_base]
    · exact observations_read_only (arguments ++ [call 0]) _ arguments_read_only e later a member p wrote
end Crypto.BlsFpSqrt.RISCV64.Standard
