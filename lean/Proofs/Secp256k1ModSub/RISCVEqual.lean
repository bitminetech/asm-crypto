import Proofs.Secp256k1ModSub.RISCVEffects
import Proofs.Secp256k1ModSub.RISCVAccess
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailSecp256k1ModSubDecode
import Reference.ModularSub
import Reference.ModularAdd
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.Secp256k1.ModSub.RISCV64

open Crypto.P256.ModAdd
open Crypto.P256.ModSub (referenceDifference)
open Crypto.Ed25519.ScalarAdd.RISCV64 (execute readLimbs wordAt writeLimbs SameAddresses CallGrants)

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length run_keeps_register)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions PlacedSailTransfer OwnedTiming within_scope aligned_link)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent Width)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage SailRun)
local notation "Loaded" => Crypto.P256.ModAdd.RISCV64.Linked.Loaded instructions
local notation "Scheduled" => Crypto.P256.ModAdd.RISCV64.Linked.Scheduled instructions
open EthLib.Base.ByteOrder (ofLE toLE)

def resultRegion (s : CPU) : Region := ⟨s.reg 13#5, 32⟩
def leftRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def rightRegion (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def modulusRegion (size : Nat) (s : CPU) : Region := ⟨s.reg 12#5, size⟩
def codeRegion (base : Addr) : Region := ⟨base, byteLength instructions + 2⟩

def scopeAt (size : Nat) (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (leftRegion s).Contains p ∨
    (rightRegion s).Contains p ∨ (modulusRegion size s).Contains p
  exclusive p := (resultRegion s).Contains p

structure Readable (r : Region) (m : Crypto.RISCV64.Memory) : Prop where
  extent : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Invocation (modulusBytes : Nat) (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : Loaded base cpu.mem
  baseAligned : base.toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  resultAligned : (cpu.reg 13#5).toNat % 8 = 0
  leftAligned : (cpu.reg 10#5).toNat % 8 = 0
  rightAligned : (cpu.reg 11#5).toNat % 8 = 0
  modulusAligned : (cpu.reg 12#5).toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  resultValid : (resultRegion cpu).Valid
  separateLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  separateRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  separateCode : (resultRegion cpu).Disjoint (codeRegion base)
  separateModulus : (resultRegion cpu).Disjoint (modulusRegion modulusBytes cpu)
  modulusEnough : 32 ≤ modulusBytes
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  modulus : Readable (modulusRegion modulusBytes cpu) cpu.mem
  executable : cpu.mem.canExec base (byteLength instructions + 2) = true
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scopeAt modulusBytes base cpu) cpu.mem
  leftBound : (readLimbs cpu.mem (cpu.reg 10#5)).value < (readLimbs cpu.mem (cpu.reg 12#5)).value
  rightBound : (readLimbs cpu.mem (cpu.reg 11#5)).value < (readLimbs cpu.mem (cpu.reg 12#5)).value

end Crypto.Secp256k1.ModSub.RISCV64
