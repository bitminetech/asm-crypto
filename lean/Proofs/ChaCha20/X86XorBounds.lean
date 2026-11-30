import Proofs.ChaCha20.X86XorPath

namespace Crypto.ChaCha20.X86_64

open X86

theorem copy_path_length (w : CopyWidth) (n : Nat) : (copyPath w n).length = 6 * n := by
  have cycle : w.cycle.length = 6 := by cases w <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [copyPath, List.length_append, cycle, ih, Nat.mul_succ, Nat.add_comm]

private theorem iteration_path_length (s : Cpu) :
    (iterationPath s).length ≤ blockPath.length + 393 := by
  unfold iterationPath
  simp only [List.length_append, copy_path_length]
  have sizes : blockArguments.length = 4 ∧ selectChunk.length = 3 := ⟨rfl, rfl⟩
  simp only [sizes.1, sizes.2, List.length_singleton]
  split
  · rw [copy_path_length]
    omega
  · rw [copy_path_length]
    omega

private theorem chunks_path_length (n : Nat) (s : Cpu) :
    (chunksPath n s).length ≤ 2 + (blockPath.length + 399) * n := by
  induction n generalizing s with
  | zero => simp only [chunksPath, Nat.mul_zero, Nat.add_zero]; decide
  | succ n ih =>
    unfold chunksPath
    have body := iteration_path_length (execute inputGuard s)
    have guard : inputGuard.length = 2 := rfl
    have jump : advanceStream.length = 4 := rfl
    simp only [List.length_append, guard, Nat.mul_succ]
    split
    · simp only [List.length_nil]
      omega
    · simp only [List.length_append, jump]
      have tail := ih (advancedChunk s)
      omega

theorem xor_path_bound (s : Cpu) :
    (xorPath s).length ≤ 23 + (blockPath.length + 399) * ((streamLength (streamSetup s) + 63) / 64) := by
  have first : xorEnter.length = 13 := rfl
  have last : xorReturn.length = 8 := rfl
  unfold xorPath
  simp only [first, last, List.length_append]
  have body := chunks_path_length ((streamLength (streamSetup s) + 63) / 64) (streamSetup s)
  omega

end Crypto.ChaCha20.X86_64
