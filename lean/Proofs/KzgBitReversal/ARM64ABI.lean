import Proofs.KzgBitReversal.ARM64Scheduling
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved preservesRegisters instruction_register_frame)
open Crypto.Poly1305.ARM64 (Replay)

def frameInstruction (i : Arm64.Instr) : Bool :=
  preservesRegisters nativeSaved i || decide (i = variableShift)

private theorem register_frame (i : Arm64.Instr) (s : Arm64.State)
    (ok : frameInstruction i = true) :
    RegisterFrame nativeSaved s (Crypto.ChaCha20.ARM64.execute i s) := by
  have valid : preservesRegisters nativeSaved i = true ∨ i = variableShift := by
    simpa only [frameInstruction, Bool.or_eq_true, decide_eq_true_eq] using ok
  rcases valid with ordinary | rfl
  · exact instruction_register_frame nativeSaved s i ordinary
  · change RegisterFrame nativeSaved s (runDecoded [variableShift] s)
    rw [shift_effect]
    refine ⟨?_, rfl, rfl, rfl⟩
    intro r held
    have other : r ≠ 11#5 := by
      rintro rfl
      contradiction
    simp only [Arm64.Reg.x11, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
    split <;> simp [other]

theorem decoded_frame (code : List Arm64.Instr) (s : Arm64.State)
    (safe : code.all frameInstruction = true) : RegisterFrame nativeSaved s (runDecoded code s) := by
  induction code generalizing s with
  | nil => exact RegisterFrame.refl nativeSaved s
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    exact (register_frame i s safe.1).trans (ih _ safe.2)

def permittedFrame (i : Arm64.Instr) : Bool := allowedInstruction i && frameInstruction i

private theorem fragments_valid :
    ([zeroSize] ++ finish : List Arm64.Instr).all permittedFrame = true ∧
    setup.all permittedFrame = true ∧ indexPair.all permittedFrame = true ∧
    addresses.all permittedFrame = true ∧ exchange.all permittedFrame = true ∧
    advance.all permittedFrame = true := by decide +kernel

private theorem exchange_all (n : Nat) : (exchangeCode n).all permittedFrame = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [exchangeCode, List.all_append, fragments_valid.2.2.2.2.1, ih, Bool.and_true]

private theorem visit_all (bits stride : Nat) (i : Index bits) :
    (visitCode stride i).all permittedFrame = true := by
  unfold visitCode
  simp only [List.all_append, fragments_valid.2.2.1, Bool.true_and]
  split
  · simp only [List.all_append, fragments_valid.2.2.2.1, exchange_all, Bool.and_self]
  · rfl

private theorem scan_all (bits stride n i : Nat) : (scanCode bits stride n i).all permittedFrame = true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scanCode]
    split
    · simp only [List.all_append, fragments_valid.2.2.2.2.2, visit_all, ih, Bool.and_self]
    · rfl

theorem invocation_allowed (bits stride : Nat) :
    (invocationCode bits stride).all allowedInstruction = true ∧
      (invocationCode bits stride).all frameInstruction = true := by
  have valid : (invocationCode bits stride).all permittedFrame = true := by
    obtain ⟨ends, startup, _, _, _, _⟩ := fragments_valid
    have guard : permittedFrame zeroSize = true := by decide +kernel
    have done : finish.all permittedFrame = true := by decide +kernel
    unfold invocationCode
    by_cases zero : stride = 0 <;>
      simp [zero, guard, done, startup, List.all_append, scan_all]
  have every (i : Arm64.Instr) (h : i ∈ invocationCode bits stride) :
      allowedInstruction i = true ∧ frameInstruction i = true := by
    simpa only [permittedFrame, Bool.and_eq_true] using List.all_eq_true.mp valid i h
  exact ⟨List.all_eq_true.mpr (fun i h => (every i h).1), List.all_eq_true.mpr (fun i h => (every i h).2)⟩

private theorem exchange_length (n : Nat) : (exchangeCode n).length = 6 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exchangeCode, List.length_append, ih]
    change 6 + 6 * n = 6 * (n + 1)
    omega

private theorem visit_length (bits stride : Nat) (i : Index bits) :
    (visitCode stride i).length ≤ 9 + 6 * (stride / 16) := by
  unfold visitCode
  split
  · simp only [List.length_append, exchange_length]
    change 4 + (5 + 6 * (stride / 16)) ≤ _
    omega
  · change 4 ≤ _
    omega

private theorem scan_bound (bits stride n i : Nat) :
    (scanCode bits stride n i).length ≤ n * (12 + 6 * (stride / 16)) := by
  induction n generalizing i with
  | zero => simp [scanCode]
  | succ n ih =>
    rw [scanCode, Nat.succ_mul]
    split
    · rw [List.length_append, List.length_append]
      have visit := visit_length bits stride ⟨i, ‹_›⟩
      have tail := ih (i + 1)
      change (visitCode stride _).length + 3 + (scanCode bits stride n (i + 1)).length ≤ _
      omega
    · simp

theorem invocation_bound (bits stride : Nat) :
    (invocationCode bits stride).length ≤ 6 + 2 ^ bits * (12 + 6 * (stride / 16)) := by
  unfold invocationCode
  split
  · simp [finish]
    omega
  · have bound := scan_bound bits stride (2 ^ bits) 0
    simp only [List.length_append, List.length_cons, List.length_nil, finish]
    change 1 + (3 + (scanCode bits stride (2 ^ bits) 0).length) + 2 ≤ _
    omega

end Crypto.KzgBitReversal.ARM64
