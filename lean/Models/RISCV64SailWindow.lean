import Models.RISCV64SailBoard

namespace Crypto.RISCV64.SailPort

/-- Pointwise RAM placement for the bytes of a naturally-sized scalar access
implies placement for the entire physical request. -/
theorem RAMWindow.of_bytes {a : Addr} {w : Width}
    (bytes : ∀ j < w.bytes, RAMWindow (a + BitVec.ofNat 64 j) 1) : RAMWindow a w.bytes := by
  have positive : 0 < w.bytes := by cases w <;> decide
  have bound : w.bytes ≤ 8 := by cases w <;> decide
  have first := bytes 0 positive
  change RAMWindow (a + 0#64) 1 at first
  rw [BitVec.add_zero] at first
  have start := first.1
  have finish := first.2
  have last := (bytes (w.bytes-1) (by omega)).2
  have small : w.bytes - 1 < 2^64 := by omega
  have nowrap : a.toNat + (w.bytes-1) < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt nowrap] at last
  exact ⟨start, by omega⟩

end Crypto.RISCV64.SailPort
