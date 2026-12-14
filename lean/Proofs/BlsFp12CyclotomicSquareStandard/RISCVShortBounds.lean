import Proofs.BlsFp12CyclotomicSquareStandard.RISCVChildResult

namespace Crypto.BlsFp12CyclotomicSquareStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Square.RISCV64 (ReadWindow WriteWindow)

theorem byte_of_words (r : Region) (valid : r.Valid) (width : r.bytes % 8 = 0) (p : Addr)
    (inside : r.Contains p) :
    ∃ off lane : Nat, off % 8 = 0 ∧ off + 8 ≤ r.bytes ∧ lane < 8 ∧
      r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 lane = p := by
  obtain ⟨offset, equality⟩ := Crypto.ARM64.Imported.disclosure_region_offset r p inside
  let off := 8 * (offset.val / 8)
  let lane := offset.val % 8
  have fit := offset.isLt
  have split : off + lane = offset.val := by dsimp [off, lane]; omega
  refine ⟨off, lane, ?_, ?_, Nat.mod_lt _ (by decide), ?_⟩
  · simp [off]
  · dsimp [off]; omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, split, ← equality]

theorem read_bytes {r : Region} {m : Memory} (valid : r.Valid) (width : r.bytes % 8 = 0)
    (reads : ReadWindow r m) (p : Addr) (inside : r.Contains p) : m.canRead p 1 = true := by
  obtain ⟨off, lane, align, fit, laneFit, address⟩ := byte_of_words r valid width p inside
  have allowed := reads off align fit
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at allowed
  have within : Crypto.RISCV64.InRegion (r.base + BitVec.ofNat 64 off) 8 p .byte :=
    ⟨lane, by change lane + 1 ≤ 8; omega, Nat.mod_one _, address.symm⟩
  exact within.readable allowed.2

theorem write_bytes {r : Region} {m : Memory} (valid : r.Valid) (width : r.bytes % 8 = 0)
    (writes : WriteWindow r m) (p : Addr) (inside : r.Contains p) : m.canWrite p 1 = true := by
  obtain ⟨off, lane, align, fit, laneFit, address⟩ := byte_of_words r valid width p inside
  have allowed := writes off align fit
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at allowed
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
  intro k hk
  have z : k = 0 := by omega
  rw [z, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero, ← address]
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp allowed.2 lane laneFit

theorem work_start {base : Addr} (c : Invocation base) :
    (layout c.cpu).workBase.toNat % 16 = 0 ∧ 1248 ≤ (layout c.cpu).workBase.toNat := by
  have h := c.stackAvailable
  have ha := c.stackAligned
  change 1840 ≤ _ at h
  have e := Crypto.HMACSHA256.frame_base_end (c.cpu.reg 2) 592 (by omega)
  change (c.cpu.reg 2 - 592#64).toNat % 16 = 0 ∧ 1248 ≤ (c.cpu.reg 2 - 592#64).toNat
  omega

theorem child_even {origin s : CPU} {site : Site} {off : Nat}
    (go : Entered origin s site off) (even : off % 2 = 0) (start : origin.pc.toNat % 2 = 0) :
    (s.reg 1#5).toNat % 2 = 0 := by
  rw [go.link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

end Crypto.BlsFp12CyclotomicSquareStandard.RISCV64
