import Proofs.BlsFp12CyclotomicPow.BitScan

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

def seek (word : BitVec 64) : Nat → Nat
  | 0 => 0
  | n+1 => if word >>> (n + 1) = 0#64 then seek word n else n + 1

theorem seek_from (word : BitVec 64) (nonzero : word ≠ 0#64) (start : Nat)
    (above : topBit word ≤ start) : seek word start = topBit word := by
  induction start with
  | zero =>
    unfold seek
    omega
  | succ n previous =>
    by_cases hit : n + 1 = topBit word
    · have nonzeroShift : word >>> (n + 1) ≠ 0#64 := by
        intro zero
        have natZero := congrArg BitVec.toNat zero
        rw [shifted_nat, hit, prefix_top word nonzero] at natZero
        contradiction
      simpa [seek, nonzeroShift] using hit
    · have zeroShift : word >>> (n + 1) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [shifted_nat]
        exact prefix_above_top word nonzero (by omega)
      simpa [seek, zeroShift] using previous (by omega)

theorem seek_from_top_lane (word : BitVec 64) (nonzero : word ≠ 0#64) :
    seek word 63 = topBit word :=
  seek_from word nonzero 63 (Nat.le_of_lt_succ (top_in_word word nonzero))

end Crypto.BlsFp12CyclotomicPow.RISCV64
