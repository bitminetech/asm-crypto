import Proofs.AES128CTR.RISCV64Linked
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Access)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

theorem word_region_aligned (region : Region) (off : Nat) (base : region.base.toNat % 8 = 0) (aligned : off % 8 = 0) :
    (region.base + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem word_region_read (s : CPU) (region : Region) (valid : region.Valid)
    (grant : ∀ p, region.Contains p → s.mem.canRead p 1 = true)
    (off : Nat) (inside : off + 8 ≤ region.bytes) (base : region.base.toNat % 8 = 0) (aligned : off % 8 = 0) :
    (Access.read (region.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  have word := caller_region_read s.mem region valid grant off 8 inside
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, word_region_aligned region off base aligned,
    beq_self_eq_true, Bool.true_and] using word

theorem word_region_write (s : CPU) (region : Region) (valid : region.Valid)
    (grant : ∀ p, region.Contains p → s.mem.canWrite p 1 = true)
    (off : Nat) (inside : off + 8 ≤ region.bytes) (base : region.base.toNat % 8 = 0) (aligned : off % 8 = 0) :
    (Access.write (region.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  have word := caller_region_write s.mem region valid grant off 8 inside
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, word_region_aligned region off base aligned,
    beq_self_eq_true, Bool.true_and] using word

end Crypto.AES128CTR.RISCV64
