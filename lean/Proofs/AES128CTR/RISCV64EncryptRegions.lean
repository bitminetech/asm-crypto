import Proofs.AES128CTR.RISCV64EncryptReplay
import Proofs.AES128CTR.RISCV64CtrXorReplay
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)
open Crypto.Poly1305.RISCV64 (savedBase savedOffset)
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

def encryptStackRegion (s : CPU) : Region := stackRegion (s.reg 2#5) 432
def encryptDataRegion (s : CPU) : Region := ⟨encrypt4Buffer s, 64⟩
def encryptKeyRegion (s : CPU) : Region := ⟨s.reg 10#5, 704⟩

structure Encrypt4Regions (s : CPU) : Prop where
  available : 432 ≤ (s.reg 2#5).toNat
  aligned : (s.reg 2#5).toNat % 16 = 0
  stackRead : ∀ p, (encryptStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (encryptStackRegion s).Contains p → s.mem.canWrite p 1 = true
  dataValid : (encryptDataRegion s).Valid
  dataAligned : (encrypt4Buffer s).toNat % 8 = 0
  dataRead : ∀ p, (encryptDataRegion s).Contains p → s.mem.canRead p 1 = true
  dataWrite : ∀ p, (encryptDataRegion s).Contains p → s.mem.canWrite p 1 = true
  keyValid : (encryptKeyRegion s).Valid
  keyAligned : (s.reg 10#5).toNat % 8 = 0
  keyRead : ∀ p, (encryptKeyRegion s).Contains p → s.mem.canRead p 1 = true

private theorem stack_base (s : CPU) : (encryptStackRegion s).base = savedBase s - 320#64 := by
  change s.reg 2#5 - 432#64 = s.reg 2#5 - 112#64 - 320#64
  rw [BitVec.sub_sub]
  rfl

private theorem saved_address (s : CPU) (slot : FrameSlot) :
    savedBase s + savedOffset 0 slot = (encryptStackRegion s).base + BitVec.ofNat 64 (320 + 8 * slot.index) := by
  rw [stack_base, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel, savedOffset, Nat.zero_add]

private theorem saved_bound (slot : FrameSlot) (hit : slot ∈ frameSlots) : 320 + 8 * slot.index + 8 ≤ 432 := by
  have check : frameSlots.all (fun slot => decide (slot.index < 13)) = true := by decide +kernel
  have small := of_decide_eq_true (List.all_eq_true.mp check slot hit)
  omega

theorem encrypt_permissions_of_regions (s : CPU) (r : Encrypt4Regions s) : Encrypt4Permissions s := by
  have stackValid : (encryptStackRegion s).Valid := stackRegion_valid _ _ r.available
  have stackAligned : (encryptStackRegion s).base.toNat % 8 = 0 := by
    have a := stackRegion_aligned (s.reg 2#5) 432 r.aligned (by decide) r.available
    change (encryptStackRegion s).base.toNat % 16 = 0 at a
    omega
  have stackRead (n : Nat) (inside : n + 8 ≤ 432) (aligned : n % 8 = 0) :=
    word_region_read s (encryptStackRegion s) stackValid r.stackRead n inside stackAligned aligned
  have stackWrite (n : Nat) (inside : n + 8 ≤ 432) (aligned : n % 8 = 0) :=
    word_region_write s (encryptStackRegion s) stackValid r.stackWrite n inside stackAligned aligned
  constructor
  · intro slot here
    rw [saved_address]
    exact stackRead _ (saved_bound slot here) (by omega)
  · intro slot here
    rw [saved_address]
    exact stackWrite _ (saved_bound slot here) (by omega)
  · intro i
    rw [← stack_base]
    exact stackRead _ (by have := i.isLt; omega) (by omega)
  · intro i
    rw [← stack_base]
    exact stackWrite _ (by have := i.isLt; omega) (by omega)
  · intro i
    exact word_region_read s (encryptDataRegion s) r.dataValid r.dataRead _ (by change 8 * i.val + 8 ≤ 64; have := i.isLt; omega)
      r.dataAligned (by omega)
  · intro i
    exact word_region_write s (encryptDataRegion s) r.dataValid r.dataWrite _ (by change 8 * i.val + 8 ≤ 64; have := i.isLt; omega)
      r.dataAligned (by omega)
  · intro slot i
    unfold mixLaneAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact word_region_read s (encryptKeyRegion s) r.keyValid r.keyRead _
      (by change 64 * slot.val + 8 * i.val + 8 ≤ 704; have := slot.isLt; have := i.isLt; omega) r.keyAligned (by omega)

attribute [local irreducible] ctrEncryptEntry executeEncrypt4 ctrStaged

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
private theorem encrypt_batch_observed_of_regions (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x170)
    (aligned : base.toNat % 2 = 0) (access : Encrypt4Access (ctrEncryptEntry s))
    (regions : Encrypt4Regions (ctrEncryptEntry s))
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base (ctrEncryptEntry s) (encryptEvents (ctrEncryptEntry s)) (ctrEncryptBatch s) ∧
      (encryptEvents (ctrEncryptEntry s)).length ≤ encrypt4Budget := by
  have args := ctr_encrypt_entry_effect base s pc
  unfold ctrEncryptBatch
  generalize ctrEncryptEntry s = ready at args access regions ⊢
  have sameMem : ready.mem = s.mem := by rw [show ready = _ from args]; rfl
  have sameCode : CtrCodeLoaded base ready.mem := by rw [sameMem]; exact code
  have executable : CodeExecutable base ready := by
    intro routine
    refine ⟨(entry routine).align, ?_⟩
    rw [sameMem]
    exact (entry routine).executable
  exact encrypt4_observed base ready (congrArg CPU.pc args) aligned access (encrypt_permissions_of_regions ready regions) sameCode executable

set_option maxRecDepth 8192 in
theorem ctr_cipher_of_regions (base : BitVec 64) (s : CPU) (aligned : base.toNat % 2 = 0)
    (access : Encrypt4Access (ctrEncryptEntry (ctrStaged s)))
    (regions : Encrypt4Regions (ctrEncryptEntry (ctrStaged s))) :
    CtrIterationCipher base s encrypt4Budget := by
  intro events run pc code entry
  exact encrypt_batch_observed_of_regions base (ctrStaged s) pc aligned access regions code entry

end Crypto.AES128CTR.RISCV64
