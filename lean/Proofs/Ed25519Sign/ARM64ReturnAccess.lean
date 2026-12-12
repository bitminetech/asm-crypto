import Proofs.Ed25519Sign.ARM64ReturnTrace

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice stackRegion_valid regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (frameReturnEvents)

def returnTrace (pc sp destination link : Word) : List InstructionObservation :=
  copyTrace pc sp destination ++ restoreTrace (pc + 32#64) sp link

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1700000 in
private theorem accesses_copy (pc sp dest : Word) (i : Fin 8) :
    let ev := (copyTrace pc sp dest)[i.val]'(by change i.val < 8; exact i.isLt)
    ev.pc = pc + BitVec.ofNat 64 (4 * i.val) ∧
      ∀ a ∈ ev.accesses, a.bytes = 8 ∧
        ((∃ j < 4, a.address = sp + 64#64 + BitVec.ofNat 64 (8 * j) ∧ a.write = false) ∨
        (∃ j < 4, a.address = dest + BitVec.ofNat 64 (8 * j) ∧ a.write = true)) := by
  fin_cases i
  all_goals
    constructor
    · rfl
    · intro a member
      first
        | exact False.elim (List.not_mem_nil member)
        | have member : a ∈ [_, _] := member
          rcases List.mem_cons.mp member with first | second
          · subst a
            first
              | exact ⟨rfl, .inl ⟨0, by decide, (BitVec.add_zero _).symm, rfl⟩⟩
              | exact ⟨rfl, .inl ⟨2, by decide, by rw [BitVec.add_assoc]; rfl, rfl⟩⟩
              | exact ⟨rfl, .inr ⟨0, by decide, (BitVec.add_zero _).symm, rfl⟩⟩
              | exact ⟨rfl, .inr ⟨2, by decide, rfl, rfl⟩⟩
          · replace second := List.mem_singleton.mp second
            subst a
            first
              | exact ⟨rfl, .inl ⟨1, by decide, rfl, rfl⟩⟩
              | exact ⟨rfl, .inl ⟨3, by decide, by simp only [BitVec.add_assoc]; rfl, rfl⟩⟩
              | exact ⟨rfl, .inr ⟨1, by decide, rfl, rfl⟩⟩
              | exact ⟨rfl, .inr ⟨3, by decide, by rw [BitVec.add_assoc]; rfl, rfl⟩⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1700000 in
private theorem accesses_restore (pc sp link : Word) (i : Fin 8) :
    let ev := (restoreTrace pc sp link)[i.val]'(by change i.val < 8; exact i.isLt)
    ev.pc = pc + BitVec.ofNat 64 (4 * i.val) ∧
      ∀ a ∈ ev.accesses, ∃ j < 12, a.bytes = 8 ∧
        a.address = sp + 480#64 + BitVec.ofNat 64 (8 * j) ∧ a.write = false := by
  have pair (k : Nat) (fits : k + 1 < 12) (a : DataAccess)
      (seen : a ∈ [⟨false, sp + 480#64 + BitVec.ofNat 64 (8 * k), 8⟩,
        ⟨false, sp + 480#64 + BitVec.ofNat 64 (8 * k) + 8#64, 8⟩]) :
      ∃ j < 12, a.bytes = 8 ∧ a.address = sp + 480#64 + BitVec.ofNat 64 (8 * j) ∧ a.write = false := by
    rcases List.mem_cons.mp seen with h | h
    · subst a
      exact ⟨k, by omega, rfl, rfl, rfl⟩
    · replace h := List.mem_singleton.mp h
      subst a
      refine ⟨k + 1, fits, rfl, ?_, rfl⟩
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  fin_cases i
  · exact ⟨(BitVec.add_zero _).symm, fun a h => False.elim (List.not_mem_nil h)⟩
  · exact ⟨rfl, fun a h => pair 10 (by decide) a h⟩
  · exact ⟨rfl, fun a h => pair 8 (by decide) a h⟩
  · exact ⟨rfl, fun a h => pair 6 (by decide) a h⟩
  · exact ⟨rfl, fun a h => pair 4 (by decide) a h⟩
  · exact ⟨rfl, fun a h => pair 2 (by decide) a h⟩
  · refine ⟨rfl, fun a h => pair 0 (by decide) a ?_⟩
    change a ∈ [⟨false, sp + 480#64, 8⟩, ⟨false, sp + 480#64 + 8#64, 8⟩] at h
    simpa using h
  · exact ⟨rfl, fun a h => False.elim (List.not_mem_nil h)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem returnTrace_access (pc sp destination link : Word) (e : InstructionObservation)
    (seen : e ∈ returnTrace pc sp destination link) :
    (∃ i < 16, e.pc = pc + BitVec.ofNat 64 (4 * i)) ∧
    ∀ a ∈ e.accesses, ∃ j, a.bytes = 8 ∧
      ((j < 4 ∧ a.address = destination + BitVec.ofNat 64 (8 * j) ∧ a.write = true) ∨
       (j < 4 ∧ a.address = sp + 64#64 + BitVec.ofNat 64 (8 * j) ∧ a.write = false) ∨
       (j < 12 ∧ a.address = sp + 480#64 + BitVec.ofNat 64 (8 * j) ∧ a.write = false)) := by
  rcases List.mem_append.mp seen with copy | restore
  · obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp copy
    change i < 8 at hi
    have facts := accesses_copy pc sp destination ⟨i, hi⟩
    rw [← eq]
    refine ⟨⟨i, by omega, facts.1⟩, ?_⟩
    intro a member
    obtain ⟨size, reads | writes⟩ := facts.2 a member
    · obtain ⟨j, bound, address, reading⟩ := reads
      exact ⟨j, size, .inr (.inl ⟨bound, address, reading⟩)⟩
    · obtain ⟨j, bound, address, writing⟩ := writes
      exact ⟨j, size, .inl ⟨bound, address, writing⟩⟩
  · obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp restore
    change i < 8 at hi
    have facts := accesses_restore (pc + 32#64) sp link ⟨i, hi⟩
    rw [← eq]
    refine ⟨⟨8 + i, by omega, ?_⟩, ?_⟩
    · calc
        _ = pc + 32#64 + BitVec.ofNat 64 (4 * i) := facts.1
        _ = _ := by rw [BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
    · intro a member
      obtain ⟨j, bound, size, address, reading⟩ := facts.2 a member
      exact ⟨j, size, .inr (.inr ⟨bound, address, reading⟩)⟩

#print axioms returnTrace_access

end Crypto.Ed25519.Sign.ARM64
