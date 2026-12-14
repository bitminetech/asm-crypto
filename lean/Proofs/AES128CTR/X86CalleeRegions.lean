import Proofs.AES128CTR.X86Literals
import Proofs.AES128CTR.X86ExpandReplay
import Proofs.AES128CTR.X86EncryptReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.Poly1305.X86_64 (Readable Writable DataPermitted)

theorem expansion_constants_of_image (base : Val) (s : Cpu) (loaded : CtrLiteralsLoaded base s.mem)
    (table : s.regs.get .r13 = base + BitVec.ofNat 64 roundConstantOffset)
    (outside : ∀ i : Fin 10, OutsideRawExpansion s (base + BitVec.ofNat 64 roundConstantOffset + BitVec.ofNat 64 i.val)) :
    ExpansionConstants s := by
  constructor <;> intro i <;> rw [table]
  · exact loaded_round_constant base s.mem loaded i
  · exact outside i

def expandStackRegion (s : Cpu) : Region := ⟨expandStack s - 360#64, 664⟩
def expandScratchRegion (s : Cpu) : Region := ⟨(expandStackRegion s).base, 656⟩

theorem expand_scratch_valid (s : Cpu) (valid : (expandStackRegion s).Valid) :
    (expandScratchRegion s).Valid := by
  change (expandStackRegion s).base.toNat + 664 ≤ 2 ^ 64 at valid
  change (expandStackRegion s).base.toNat + 656 ≤ 2 ^ 64
  omega

theorem expand_scratch_inside (s : Cpu) (p : Val) (inside : (expandScratchRegion s).Contains p) :
    (expandStackRegion s).Contains p := by
  change (expandStackRegion s).base.toNat ≤ p.toNat ∧ p.toNat < (expandStackRegion s).base.toNat + 656 at inside
  change (expandStackRegion s).base.toNat ≤ p.toNat ∧ p.toNat < (expandStackRegion s).base.toNat + 664
  omega

def expandKeyRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 16⟩
def expandScheduleRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 704⟩

structure ExpandRegions (a : Authority) (s : Cpu) : Prop where
  stackValid : (expandStackRegion s).Valid
  keyValid : (expandKeyRegion s).Valid
  outputValid : (expandScheduleRegion s).Valid
  stackRead : ∀ p, (expandStackRegion s).Contains p → Readable a p
  stackWrite : ∀ p, (expandScratchRegion s).Contains p → Writable a p
  keyRead : ∀ p, (expandKeyRegion s).Contains p → Readable a p
  outputRead : ∀ p, (expandScheduleRegion s).Contains p → Readable a p
  outputWrite : ∀ p, (expandScheduleRegion s).Contains p → Writable a p

set_option maxRecDepth 8192 in
theorem expand_permissions_of_regions (base : Val) (a : Authority) (s : Cpu) (r : ExpandRegions a s)
    (literals : CtrLiteralsAuthority base a) : ExpandPermissions base a s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, literals.transpose, literals.bit_immutable, literals.byte_immutable, ?_, ?_⟩
  · intro n width inside
    exact data_read_of_region a _ r.stackValid r.stackRead n width inside
  · intro n width inside
    exact data_write_of_region a _ (expand_scratch_valid s r.stackValid) r.stackWrite n width inside
  · intro n inside
    exact data_read_of_region a _ r.keyValid r.keyRead n 8 inside
  · intro n inside
    exact data_read_of_region a _ r.outputValid r.outputRead n 8 inside
  · intro n inside
    exact data_write_of_region a _ r.outputValid r.outputWrite n 8 inside
  · exact literals.bitslice_direction
  · intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, round_constant_offset]
    exact literals.permitted _ 1 (by omega)
      (by have := i.isLt; change literalsOffset + 136 + i.val + 1 ≤ literalsOffset + 168; omega)

def encryptStackRegion (s : Cpu) : Region := ⟨encrypt4WorkTop s - 360#64, 424⟩
def encryptScratchRegion (s : Cpu) : Region := ⟨(encryptStackRegion s).base, 416⟩

theorem encrypt_scratch_valid (s : Cpu) (valid : (encryptStackRegion s).Valid) :
    (encryptScratchRegion s).Valid := by
  change (encryptStackRegion s).base.toNat + 424 ≤ 2 ^ 64 at valid
  change (encryptStackRegion s).base.toNat + 416 ≤ 2 ^ 64
  omega

theorem encrypt_scratch_inside (s : Cpu) (p : Val) (inside : (encryptScratchRegion s).Contains p) :
    (encryptStackRegion s).Contains p := by
  change (encryptStackRegion s).base.toNat ≤ p.toNat ∧ p.toNat < (encryptStackRegion s).base.toNat + 416 at inside
  change (encryptStackRegion s).base.toNat ≤ p.toNat ∧ p.toNat < (encryptStackRegion s).base.toNat + 424
  omega

def encryptBufferRegion (s : Cpu) : Region := ⟨encrypt4Buffer s, 64⟩
def encryptScheduleRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 704⟩

structure Encrypt4Regions (a : Authority) (s : Cpu) : Prop where
  stackValid : (encryptStackRegion s).Valid
  bufferValid : (encryptBufferRegion s).Valid
  scheduleValid : (encryptScheduleRegion s).Valid
  stackRead : ∀ p, (encryptStackRegion s).Contains p → Readable a p
  stackWrite : ∀ p, (encryptScratchRegion s).Contains p → Writable a p
  bufferRead : ∀ p, (encryptBufferRegion s).Contains p → Readable a p
  bufferWrite : ∀ p, (encryptBufferRegion s).Contains p → Writable a p
  scheduleRead : ∀ p, (encryptScheduleRegion s).Contains p → Readable a p

theorem encrypt_permissions_of_regions (base : Val) (a : Authority) (s : Cpu) (r : Encrypt4Regions a s)
    (literals : CtrLiteralsAuthority base a) : Encrypt4Permissions base a s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, literals.transpose, literals.bit_immutable, literals.byte_immutable, literals.mix, ?_⟩
  · intro n inside
    exact data_read_of_region a _ r.stackValid r.stackRead n 8 inside
  · intro n inside
    exact data_write_of_region a _ (encrypt_scratch_valid s r.stackValid) r.stackWrite n 8 inside
  · intro n inside
    exact data_read_of_region a _ r.bufferValid r.bufferRead n 8 inside
  · intro n inside
    exact data_write_of_region a _ r.bufferValid r.bufferWrite n 8 inside
  · intro n inside
    exact data_read_of_region a _ r.scheduleValid r.scheduleRead n 8 inside
  · exact literals.bitslice_direction

end Crypto.AES128CTR.X86_64
