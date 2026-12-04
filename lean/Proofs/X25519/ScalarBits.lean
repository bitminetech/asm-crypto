import Reference.X25519

namespace Crypto.X25519

/-- The machine selects one of the four scalar limbs by dividing the public
counter by 64, then shifts that limb by the counter modulo 64. -/
def scalarLimb (scalar index : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((scalar / 2 ^ (64 * index)) % 2 ^ 64)

theorem scalar_bit (scalar : Nat) (counter : Fin 255) :
    (scalarLimb scalar (counter.val / 64)).getLsbD (counter.val % 64) =
      scalar.testBit counter.val := by
  have within : counter.val % 64 < 64 := Nat.mod_lt _ (by decide)
  unfold scalarLimb BitVec.getLsbD
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  have parts : counter.val % 64 + 64 * (counter.val / 64) = counter.val := Nat.mod_add_div _ _
  simp [within, parts]

theorem scalar_slot (counter : Fin 255) : 8 * (counter.val / 64) + 8 ≤ 32 := by
  have := counter.isLt
  omega

theorem public_latch (counter : Fin 255) :
    (0 ≤ (BitVec.ofNat 64 counter.val - 1#64).toInt) ↔ 0 < counter.val := by
  have checked : ∀ i : Fin 255, (0 ≤ (BitVec.ofNat 64 i.val - 1#64).toInt) ↔ 0 < i.val := by decide +kernel
  exact checked counter

theorem mask_from_bits (previous bit : Bool) :
    -BitVec.ofNat 64 ((previous != bit).toNat) =
      if previous != bit then BitVec.allOnes 64 else 0#64 := by
  cases previous <;> cases bit <;> decide +kernel

end Crypto.X25519
