import Proofs.Keccak256.ARM64Retirement

namespace Crypto.Keccak256.ARM64

open EthLib.Cryptography.Hash.Keccak (RATE_256)

private theorem copy_count (n : Nat) : (copyPrefix n).length = 6 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyPrefix, List.length_append, ih, show copyCycle.length = 6 from rfl]
    omega

private theorem absorb_count (n : Nat) : (absorbPrefix n).length = 7 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [absorbPrefix, List.length_append, ih, show absorbCycle.length = 7 from rfl]
    omega

private theorem permutation_count (code : List Arm64.Instr) (n : Nat) :
    (permutationCode code n).length = (code.length + finishRound.length) * n := by
  induction n with
  | zero => simp [permutationCode]
  | succ n ih =>
    rw [permutationCode, List.length_append, List.length_append, ih, Nat.mul_succ, Nat.add_comm]

private theorem block_count {code : List Arm64.Instr} (identified : roundCode = some code) :
    (blockCode code).length = 7349 := by
  have count := round_length
  rw [identified] at count
  simp only [Option.map_some, Option.getD_some] at count
  simp only [blockCode, List.length_append, List.length_singleton, absorb_count, permutation_count, count]
  rfl

set_option maxRecDepth 8192 in
private theorem full_count {code : List Arm64.Instr} (identified : roundCode = some code) (n : Nat) :
    (fullBlocksCode code n).length = 7351 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fullBlocksCode, fullBlockCode, List.length_append, ih, block_count identified]
    rw [show blockGuard.length = 2 from rfl, Nat.mul_succ]

set_option maxRecDepth 8192 in
theorem instruction_count {code : List Arm64.Instr} (identified : roundCode = some code) (message : ByteArray) :
    (callCode code message).length = 7398 + 7351 * (message.size / RATE_256) + 6 * (message.size % RATE_256) := by
  simp only [callCode, finalBlockCode, tailCode, List.length_append, full_count identified,
    copy_count, block_count identified]
  have init : initializeCode.length = 18 := rfl
  have guard : blockGuard.length = 2 := rfl
  have zeros : zeroTailCode.length = 9 := rfl
  have prepare : tailSetup.length = 2 := rfl
  have branch : copyGuard.length = 2 := rfl
  have marker : suffixCode.length = 9 := rfl
  have finish : returnCode.length = 7 := rfl
  rw [init, guard, zeros, prepare, branch, marker, finish]
  omega

theorem instruction_limit {code : List Arm64.Instr} (identified : roundCode = some code) (message : ByteArray) :
    (callCode code message).length ≤ 8208 + 7351 * (message.size / RATE_256) := by
  rw [instruction_count identified]
  have remainder : message.size % RATE_256 < 136 := Nat.mod_lt _ (by decide)
  omega

end Crypto.Keccak256.ARM64
