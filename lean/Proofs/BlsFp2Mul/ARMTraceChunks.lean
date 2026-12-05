import Proofs.BlsFp2Mul.ARMTrace

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine sequential)

def fragment (i : Nat) : List Arm64.Instr :=
  (((arm64Instructions.drop (40 * i)).take 40).mapM Crypto.Keccak256.ARM64.decodeChunk).getD []

def heldAt (i : Nat) : List (BitVec 5) :=
  if i = 0 then publicEntry
  else if i < 13 then [0, 1, 2, 25, 26, 28, 30]
  else [0, 1, 2, 25, 26, 27, 28, 30]

theorem image_append {base : BitVec 64 → Arm64.Program} (before after : List Arm64.Instr) (off : Nat)
    (linear : before.all sequential = true)
    (left : checkStraightLine base off before = true)
    (right : checkStraightLine base (off + 4 * before.length) after = true) :
    checkStraightLine base off (before ++ after) = true := by
  induction before generalizing off with
  | nil => simpa using right
  | cons i before ih =>
    simp only [List.all_cons, Bool.and_eq_true] at linear
    simp only [checkStraightLine, Bool.and_eq_true] at left
    have offset : off + 4 * (i :: before).length = (off + 4) + 4 * before.length := by
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega
    rw [offset] at right
    simp only [List.cons_append, checkStraightLine, Bool.and_eq_true, linear.1, Bool.or_true, true_and]
    exact ⟨⟨left.1.1, trivial⟩, ih (off + 4) linear.2 left.2 right⟩

end Crypto.BlsFp2Mul.ARM64
