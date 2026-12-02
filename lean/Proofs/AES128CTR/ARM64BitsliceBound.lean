import Proofs.AES128CTR.ARM64Bitslice
import Proofs.AES128CTR.ARM64Linked

namespace Crypto.AES128CTR.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

private theorem straight_line_append {image : BitVec 64 → Arm64.Program} {off : Nat}
    {a b : List Arm64.Instr} (head : checkStraightLine image off a = true)
    (tail : checkStraightLine image (off + 4 * a.length) b = true)
    (flow : a.all Crypto.Poly1305.ARM64.sequential = true) :
    checkStraightLine image off (a ++ b) = true := by
  induction a generalizing off with
  | nil => simpa only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.add_zero] using tail
  | cons op rest ih =>
    simp only [checkStraightLine, Bool.and_eq_true] at head
    simp only [List.all_cons, Bool.and_eq_true] at flow
    have offEq : off + 4 + 4 * rest.length = off + 4 * (op :: rest).length := by
      simp only [List.length_cons, Nat.mul_succ]
      omega
    have next : checkStraightLine image (off + 4) (rest ++ b) = true :=
      ih head.2 (by rwa [offEq]) flow.2
    simp only [List.cons_append, checkStraightLine, Bool.and_eq_true, next]
    exact ⟨⟨head.1.1, by simp [flow.1]⟩, trivial⟩

private theorem word_sequence_flow (i : Fin 8) :
    (transposeWordCode i).all Crypto.Poly1305.ARM64.sequential = true := by
  fin_cases i <;> decide +kernel

private theorem word_sequence_length (i : Fin 8) : (transposeWordCode i).length = 12 := by
  simp [transposeWordCode, bitSwapCode]

private theorem bit_bound_from (slots : List (Fin 8)) (offset : Nat)
    (positions : ∀ (i : Nat) (present : i < slots.length), (slots[i]).val = offset + i) :
    checkStraightLine (routineImage bitsliceInstructions) (0xe0 + 48 * offset)
      (slots.flatMap transposeWordCode) = true := by
  induction slots generalizing offset with
  | nil => rfl
  | cons first rest ih =>
    have index : first.val = offset := by simpa using positions 0 (by simp)
    have start := transpose_word_bound first
    rw [index] at start
    have later (i : Nat) (present : i < rest.length) : rest[i].val = offset + 1 + i := by
      have value := positions (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using value
    have tail := ih (offset + 1) later
    simp only [List.flatMap_cons]
    apply straight_line_append start _ (word_sequence_flow first)
    simpa only [word_sequence_length, Nat.mul_succ, Nat.add_assoc] using tail

theorem bitslice_native_bits_bound :
    checkStraightLine (routineImage bitsliceInstructions) 0xe0 bitTransposeCode = true := by
  exact bit_bound_from (List.finRange 8) 0 (by simp)

theorem bitslice_native_first_bound :
    checkStraightLine (routineImage bitsliceInstructions) 0x1c [beforeBitTranspose] = true := by
  decide +kernel

theorem bitslice_native_second_bound :
    checkStraightLine (routineImage bitsliceInstructions) 0x260 [afterBitTranspose] = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bitslice_native_inverse_bytes_bound :
    checkStraightLine (routineImage bitsliceInstructions) 0x20 byteTransposeCode = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem bitslice_native_forward_bytes_bound :
    checkStraightLine (routineImage bitsliceInstructions) 0x264 byteTransposeCode = true := by
  decide +kernel

end Crypto.AES128CTR.ARM64
