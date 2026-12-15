import Proofs.BlsKeyCacheFill.RISCVPlatform
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard ScheduledCode RAMWindow ChunkCodePlacement)
open Crypto.BlsKeyValidatePoint.RISCV64 (parserStatic subgroupStatic ParserStaticImage SubgroupStaticImage NativeRun Path
  CallerMemory callerInput callerOutput code_across_cells native_agree_reg)
open Crypto.BlsKeyCacheFill.Image (riscvInstructions riscvFetchSuffix)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Keccak256 (CodeLoaded byteLength)

def fullStack (s : CPU) : Region := ⟨s.reg 2#5 - 3024#64, 3024⟩
def wrapperArea (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩
def pointBase (base : Addr) := Child.validate.receiver base
def stage (s : CPU) : Region := slice (fullStack s) 2768 144

def pointPlacement (s : CPU) : CPU := s.put 2#5 (s.reg 2#5 - 256#64)

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (wrapperArea base).Contains p ∨
    (BlsKeyValidatePoint.RISCV64.wrapperArea (pointBase base)).Contains p ∨
    parserStatic (pointBase base) p ∨ subgroupStatic (pointBase base) s p ∨ (request s).readable p
  exclusive p := (fullStack s).Contains p ∨ (request s).writable p

structure Resources (base : Addr) (s : CPU) : Prop where
  room : 3024 ≤ (s.reg 2#5).toNat
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  pc : s.pc = base
  valid : (request s).Valid
  apart : Apart (request s) (fullStack s)
  readEntry : ∀ p, (request s).writable p → s.mem.canRead p 1 = true
  loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem
  readInput : ∀ p, (request s).readable p → s.mem.canRead p 1 = true
  readStack : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true
  writeOutput : ∀ p, (request s).writable p → s.mem.canWrite p 1 = true
  wrapper : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base riscvInstructions
  wrapperSuffix : ∀ j (inside : j < riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + j))) = riscvFetchSuffix[j]
  placement : ChunkCodePlacement riscvInstructions base s.mem
  aligned : base.toNat % 8 = 0
  point : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) (pointBase base) BlsKeyValidatePoint.Image.riscvInstructions
  pointSuffix : ∀ j (inside : j < BlsKeyValidatePoint.Image.riscvFetchSuffix.size),
    UInt8.ofBitVec (s.mem.read8 (pointBase base + BitVec.ofNat 64
      (byteLength BlsKeyValidatePoint.Image.riscvInstructions + j))) = BlsKeyValidatePoint.Image.riscvFetchSuffix[j]
  pointPlace : ChunkCodePlacement BlsKeyValidatePoint.Image.riscvInstructions (pointBase base) s.mem
  parser : ParserStaticImage (pointBase base) s
  subgroup : SubgroupStaticImage (pointBase base) (pointPlacement s)
  separated : ∀ p, (scopeAt base s).exclusive p → (scopeAt base s).shared p → False
  ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1
  link : (s.reg 1#5).toNat % 2 = 0

theorem stack_valid {base : Addr} {s : CPU} (r : Resources base s) : (fullStack s).Valid := by
  unfold fullStack Region.Valid
  rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ r.room]
  change (s.reg 2#5).toNat - 3024 + 3024 ≤ 2^64
  have := (s.reg 2#5).isLt
  omega


end Crypto.BlsKeyCacheFill.RISCV64
