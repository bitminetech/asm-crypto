import Proofs.Ed25519Sign.RISCV64ScalarChildren
import Proofs.Ed25519Sign.RISCV64RootReduce
import Proofs.Ed25519Sign.RISCV64Values

namespace Crypto.Ed25519.Sign.RISCV64.Arithmetic

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.ScalarReduce (modulusWords modulus_valid negativeInverse)
open Crypto.Ed25519.ScalarReduce.RISCV64 (pool_words)
open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev pool (base : Addr) : Region := ⟨base + 6216#64, 136⟩

structure Pool (base : Addr) (s : CPU) where
  ram : RAMWindow (pool base).base 136
  read : ∀ p, (pool base).Contains p → s.mem.canRead p 1 = true
  words : ∀ i : Fin 17, s.mem.read64 ((pool base).base + BitVec.ofNat 64 (8 * i.val)) =
    BitVec.ofNat 64 modulusWords[i.val]!

def Pool.advance {base root scope} {entry : Entry base root scope} {env tick events m s}
    (poolData : Pool base root) (pre : Progress entry env tick events m s)
    (held : ∀ p, (pool base).Contains p → scope.shared p) : Pool base s := by
  refine ⟨poolData.ram, (fun p here => pre.ran.keepsReadable (.inl (held p here)) (poolData.read p here)), ?_⟩
  intro i
  refine (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ ?_).trans (poolData.words i)
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := caller_region_contains_offset (pool base) poolData.ram.noWrap (8 * i.val + j.val)
    (by change 8 * i.val + j.val < 136; have := i.isLt; have := j.isLt; omega)
  exact pre.ran.keepsShared pre.owned entry.layout.expand.separate (held _ h)

theorem Pool.order {base s} (d : Pool base s) :
    (readLimbs s.mem (pool base).base).value = Crypto.Ed25519.ScalarAdd.order := by
  have h := pool_words s.mem (pool base).base d.words 0 (by decide)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h
  rw [h]
  decide +kernel

theorem Pool.montgomery {base s} (d : Pool base s) :
    Crypto.P256.ModMul.Modulus (readLimbs s.mem (pool base).base).value
      (s.mem.read64 ((pool base).base + 32#64)).toNat := by
  rw [d.order]
  have h := d.words ⟨4, by decide⟩
  change s.mem.read64 ((pool base).base + 32#64) = BitVec.ofNat 64 negativeInverse at h
  rw [h, show (BitVec.ofNat 64 negativeInverse).toNat = negativeInverse by decide]
  exact modulus_valid

theorem Pool.r2 {base s} (d : Pool base s) :
    (readLimbs s.mem ((pool base).base + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % Crypto.Ed25519.ScalarAdd.order := by
  have h := pool_words s.mem (pool base).base d.words 9 (by decide)
  change readLimbs s.mem ((pool base).base + 72#64) = _ at h
  rw [h]
  decide +kernel

theorem stackAligned {base root scope} {s : CPU} (layout : RootLayout base root scope)
    (stack : s.reg 2#5 = root.reg 2#5 - 592#64) : (s.reg 2#5).toNat % 16 = 0 := by
  rw [stack, BitVec.toNat_sub_of_le (show (592#64 : Addr).toNat ≤ (root.reg 2#5).toNat from
    (by decide : 592 ≤ 1952).trans layout.expand.stackFits)]
  change ((root.reg 2#5).toNat - 592) % 16 = 0
  have := layout.expand.stackAligned
  have := layout.expand.stackFits
  omega

theorem frameRegion {root} (off length : Nat) :
    (regionSlice (rootFrame root) off length).base = frameBase root + BitVec.ofNat 64 off := rfl

theorem regionRead {s : CPU} {r : Region} (area : ByteArea s r.base r.bytes)
    {p} (hit : r.Contains p) : s.mem.canRead p 1 = true := by
  have lower := hit.1
  have upper := hit.2
  change r.base.toNat ≤ p.toNat at lower
  change p.toNat < r.base.toNat + r.bytes at upper
  have fit : (p - r.base).toNat < r.bytes := by rw [BitVec.toNat_sub_of_le lower]; omega
  simpa only [Crypto.ARM64.Imported.address_reconstruct] using area.read _ fit

theorem regionWrite {s : CPU} {r : Region} (area : ByteArea s r.base r.bytes)
    {p} (hit : r.Contains p) : s.mem.canWrite p 1 = true := by
  have lower := hit.1
  have upper := hit.2
  change r.base.toNat ≤ p.toNat at lower
  change p.toNat < r.base.toNat + r.bytes at upper
  have fit : (p - r.base).toNat < r.bytes := by rw [BitVec.toNat_sub_of_le lower]; omega
  simpa only [Crypto.ARM64.Imported.address_reconstruct] using area.write _ fit

end Crypto.Ed25519.Sign.RISCV64.Arithmetic
