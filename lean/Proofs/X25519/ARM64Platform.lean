import Proofs.X25519.ARM64Linked

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.Poly1305.ARM64 (call_state local_cases extraScalar)

private def keepPlatform (r : Nat) : Bool := r == 18

private def preservesPlatform (op : Arm64.Instr) : Bool :=
  match op with
  | .bl .. | .dataProc2 .. | .tbz .. => true
  | _ => preservesRegisters keepPlatform op

private def codeCheck : List (BitVec 8) → Bool
  | low :: midLow :: midHigh :: high :: rest =>
    (Arm64.decode (high ++ midHigh ++ midLow ++ low)).all preservesPlatform && codeCheck rest
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5200000 in
private theorem image_frame_check {base : BitVec 64} {program : Arm64.Program}
    (imageAt : ImageAt base program) : codeCheck program.code = true := by
  cases imageAt with
  | ladder =>
    change codeCheck (image 0).code = true
    decide +kernel
  | field job =>
    cases job
    case add => change codeCheck (Crypto.Ed25519.Add.ARM64.image 0).code = true; decide +kernel
    case sub => change codeCheck (Crypto.Ed25519.Sub.ARM64.image 0).code = true; decide +kernel
    case mul => change codeCheck (Crypto.X25519.Mul.Standard.ARM64.image 0).code = true; decide +kernel
    case scale => change codeCheck (Crypto.X25519.MulA24.ARM64.image 0).code = true; decide +kernel
  | swap =>
    change codeCheck (Crypto.X25519Cswap.ARM64.image 0).code = true
    decide +kernel
  | inverse routine =>
    cases routine
    · change codeCheck (Invert.ARM64.image 0).code = true
      decide +kernel
    · change codeCheck (Crypto.X25519.Mul.Standard.ARM64.image 0).code = true
      decide +kernel

private def wordHead : List (BitVec 8) → Option (BitVec 32)
  | low :: midLow :: midHigh :: high :: _ => some (high ++ midHigh ++ midLow ++ low)
  | _ => none

private theorem checked_at {bytes : List (BitVec 8)} {n : Nat} {word : BitVec 32} {op : Arm64.Instr}
    (checked : codeCheck bytes = true) (read : wordHead (bytes.drop (4 * n)) = some word)
    (decoded : Arm64.decode word = some op) : preservesPlatform op = true := by
  induction n generalizing bytes with
  | zero =>
    rcases bytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;>
      simp [wordHead] at read
    subst word
    simp only [codeCheck, Bool.and_eq_true, decoded, Option.all_some] at checked
    exact checked.1
  | succ n ih =>
    rcases bytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp [wordHead] at read
    · simp [Nat.mul_succ, List.drop, wordHead] at read
    · simp [Nat.mul_succ, List.drop, wordHead] at read
    · simp [Nat.mul_succ, List.drop, wordHead] at read
    · have readRest : wordHead (rest.drop (4 * n)) = some word := by
        rw [Nat.mul_succ, Nat.add_comm (4 * n), ← List.drop_drop] at read
        exact read
      simp only [codeCheck, Bool.and_eq_true] at checked
      exact ih checked.2 readRest

private theorem image_platform {base : BitVec 64} {program : Arm64.Program} (linked : ImageAt base program)
    {pc : BitVec 64} {op : Arm64.Instr} (fetch : program.fetch pc = some op) : preservesPlatform op = true := by
  let offset := (pc - program.base).toNat
  unfold Arm64.Program.fetch at fetch
  split at fetch
  · contradiction
  obtain ⟨word, read, decoded⟩ := Option.bind_eq_some_iff.mp fetch
  change (if offset % 4 ≠ 0 then none else wordHead (program.code.drop offset)) = some word at read
  split at read
  · contradiction
  · rename_i aligned
    have position : 4 * (offset / 4) = offset := by
      have r : offset % 4 = 0 := Classical.not_not.mp aligned
      have h := Nat.mod_add_div offset 4
      omega
    rw [← position] at read
    exact checked_at (image_frame_check linked) read decoded

theorem StepForm.platform_frame {op : Arm64.Instr} (form : StepForm op) (s : Arm64.State)
    (checked : preservesPlatform op = true) : RegisterFrame keepPlatform s (execute op s) := by
  cases form with
  | indexed =>
    rw [indexedShift_effect]
    refine ⟨?_, rfl, rfl, rfl⟩
    intro r held
    have eq : r = 18#5 := BitVec.eq_of_toNat_eq (by simpa only [keepPlatform, beq_iff_eq] using held)
    subst r
    rfl
  | ordinary f =>
    cases f with
    | localStep allowed =>
      apply instruction_register_frame
      rcases local_cases allowed with basic | extra
      · cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at basic
        all_goals exact checked
      · cases op <;> simp only [extraScalar, Bool.false_eq_true] at extra
        all_goals exact checked
    | call disp =>
      rw [call_state]
      refine ⟨?_, rfl, rfl, rfl⟩
      intro r held
      have eq : r = 18#5 := BitVec.eq_of_toNat_eq (by simpa only [keepPlatform, beq_iff_eq] using held)
      subst r
      rfl
    | shift =>
      rw [Invert.ARM64.shift_effect]
      refine ⟨?_, rfl, rfl, rfl⟩
      intro r held
      have eq : r = 18#5 := BitVec.eq_of_toNat_eq (by simpa only [keepPlatform, beq_iff_eq] using held)
      subst r
      rfl
    | skip =>
      rw [Invert.ARM64.skip_effect]
      split <;> exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem LinkedReplay.platform_frame {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedReplay base s events out) :
    out.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧ out.vregs = s.vregs ∧ out.fpsr = s.fpsr ∧
      out.tpidrEl0 = s.tpidrEl0 := by
  have frame : RegisterFrame keepPlatform s out := by
    induction path with
    | nil => exact RegisterFrame.refl _ _
    | step form _ program decoded _ _ ih =>
      exact (form.platform_frame _ (image_platform program decoded)).trans ih
  exact ⟨frame.regs 18 (by decide), frame.vectors, frame.fpsr, frame.threadPointer⟩

end Crypto.X25519.Ladder.ARM64
