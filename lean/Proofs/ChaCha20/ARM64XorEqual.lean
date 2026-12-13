import Proofs.ChaCha20.ARM64XorEntry

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Keccak256.ARM64 (destinations scalar_preserves_context scalar_preserves_gpr)

private def keepsX18 (i : Arm64.Instr) : Bool :=
  (destinations i).all (fun r => decide (r ≠ .x18))

private theorem copy_keeps (w : CopyWidth) (n : Nat) : (copyPath w n).all keepsX18 = true := by
  have preserve : w.code.all keepsX18 = true := by cases w <;> decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [copyPath, List.replicate_succ, List.flatten_cons, List.all_append, preserve, Bool.true_and] using ih

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
private theorem body_keeps (s : Arm64.State) : (iterationPath s).all keepsX18 = true := by
  have h₁ : (blockArgs ++ [callBlock] ++ blockPath).all keepsX18 = true := by decide +kernel
  have h₂ : (nextSlice ++ initIndex).all keepsX18 = true := by decide +kernel
  have h₃ := copy_keeps (selectWidth s) (transferCount s)
  rw [iterationPath, List.all_append, List.all_append, List.all_append, h₁, h₃]
  simpa only [List.all_append, Bool.true_and, Bool.and_true] using h₂

private theorem chunks_keep (n : Nat) (s : Arm64.State) : (chunksPath n s).all keepsX18 = true := by
  have guard : inputGuard.all keepsX18 = true := by decide +kernel
  have back : backToInputGuard.all keepsX18 = true := by decide +kernel
  induction n generalizing s with
  | zero => exact guard
  | succ n ih =>
    rw [chunksPath]
    by_cases full : 64 ≤ remainingBytes s <;>
      simp [full, List.all_append, guard, back, body_keeps, ih]

private theorem xor_tail_keeps (s : Arm64.State) : (xorTailPath s).all keepsX18 = true := by
  have exit : xorExit.all keepsX18 = true := by decide +kernel
  simp [xorTailPath, List.all_append, exit, chunks_keep]

private theorem Replay.xor_stable {base : Address} {s t : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (replay : Replay base s code events t)
    (allowed : code.all localInstruction = true) (x18 : code.all keepsX18 = true) :
    returnStable t = returnStable s ∧ t.readReg64 .x18 = s.readReg64 .x18 := by
  induction replay with
  | nil => exact ⟨rfl, rfl⟩
  | @step s t i rest obs _ _ next ih =>
    simp only [List.all_cons, Bool.and_eq_true, localInstruction, Bool.or_eq_true, decide_eq_true_eq] at allowed
    have ⟨context, platform⟩ := ih (by simpa [localInstruction] using allowed.2)
      (Bool.and_eq_true_iff.mp x18).2
    have noWrite : (.x18 : Arm64.Reg) ∉ destinations i := by
      intro member
      exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp x18).1 .x18 member) rfl
    rcases allowed.1 with ordinary | rfl
    · exact ⟨context.trans (scalar_preserves_context i s ordinary next.running),
        platform.trans (scalar_preserves_gpr i s 18#5 ordinary noWrite)⟩
    · exact ⟨context, platform⟩

private theorem modeled_nonvolatile {s t : Arm64.State} (result : XorResult s t)
    (platform : t.readReg64 .x18 = s.readReg64 .x18) : nonvolatile t = nonvolatile s := by
  have identity : ∀ i : Fin 13, i.val = 0 ∨ ∃ j : Fin 12,
    (.gpr (BitVec.ofNat 5 (18 + i.val)) : Arm64.Reg) = savedRegister j.val := by decide +kernel
  funext i
  rcases identity i with zero | ⟨j, yes⟩
  · have value : i = 0 := Fin.ext zero
    subst i
    exact platform
  · simpa only [nonvolatile, yes] using result.saved j

theorem xor_linked_abi {base : Address} {raw s t : Arm64.State} {events : List InstructionObservation}
    (replay : Replay base raw (xorLinkedSetup ++ xorTailPath s) events t)
    (result : XorResult s t) (entry : ModeledCPUABI raw s) : ModeledCPUABI raw t := by
  have start : xorLinkedSetup.all localInstruction = true := by decide +kernel
  have keeps : xorLinkedSetup.all keepsX18 = true := by decide +kernel
  obtain ⟨stable, platform⟩ := replay.xor_stable
    (by simp [start, xor_tail_allowed]) (by simp [keeps, xor_tail_keeps])
  have model := modeled_cpu_abi raw t stable
    ((modeled_nonvolatile result (platform.trans (entry.x18_to_x30 ⟨18, by decide⟩ (by decide)).symm)).trans
      entry.nonvolatile) (result.stack.trans entry.stack)
  exact model

end Crypto.ChaCha20.ARM64
