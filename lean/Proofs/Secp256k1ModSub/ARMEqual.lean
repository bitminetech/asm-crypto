import Proofs.Secp256k1ModSub.ARMSerial
import Reference.ModularSub
import Reference.ModularAdd
import Proofs.ARM64.ImportedABI
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.ModSub.ARM64

open Crypto.P256.ModAdd
open Crypto.Ed25519.ScalarAdd.ARM64 (Access ReadBlock writeLimbs readLimbs wordAt publicRegisters)
open Crypto.P256.ModSub (referenceDifference)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE)

def resultRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x3, 32⟩
def leftRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def rightRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def modulusRegion (modulusBytes : Nat) (s : Arm64.State) : Region := ⟨s.readReg64 .x2, modulusBytes⟩
def programRegion (base : Word) : Region := ⟨base, 92⟩

def scopeAt (modulusBytes : Nat) (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (programRegion base).Contains p ∨
    (leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (modulusRegion modulusBytes s).Contains p
  exclusive p := (resultRegion s).Contains p

abbrev encodeLimbs (words : Words) : NumberBytes := toLE 32 words.value

private theorem encoded_value (words : Words) : ofLE (encodeLimbs words) = words.value := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt words.value_lt

structure Readable (r : Region) (m : Arm64.Memory) : Prop where
  valid : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Invocation (modulusBytes : Nat) (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  codeLoaded : (program base).CodeLoaded cpu.mem
  codeValid : (programRegion base).Valid
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  resultAligned : (cpu.readReg64 .x3).toNat % 8 = 0
  leftAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  rightAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  modulusAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  modulusEnough : 32 ≤ modulusBytes
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  modulus : Readable (modulusRegion modulusBytes cpu) cpu.mem
  resultValid : (resultRegion cpu).Valid
  resultLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  resultRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  resultCode : (resultRegion cpu).Disjoint (programRegion base)
  resultModulus : (resultRegion cpu).Disjoint (modulusRegion modulusBytes cpu)
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scopeAt modulusBytes base cpu) cpu.mem
  leftBound : (readLimbs cpu.mem (cpu.readReg64 .x0)).value < (readLimbs cpu.mem (cpu.readReg64 .x2)).value
  rightBound : (readLimbs cpu.mem (cpu.readReg64 .x1)).value < (readLimbs cpu.mem (cpu.readReg64 .x2)).value

def Invocation.Environment {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) :=
  BorrowEnvironment (scopeAt modulusBytes base call.cpu) (fun _ => True)

private theorem readable_block {r : Region} {m : Arm64.Memory} (size : 32 ≤ r.bytes)
    (h : Readable r m) : ReadBlock m r.base := by
  have each (off : Nat) (fit : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ h.valid h.read off 8 (Nat.le_trans fit size)
  exact ⟨by simpa using each 0 (by decide), each 8 (by decide), each 16 (by decide), each 24 (by decide)⟩

theorem Invocation.access {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) : Access call.cpu := by
  have write (off : Nat) (fit : off + 8 ≤ 32) :
      call.cpu.mem.canWrite (call.cpu.readReg64 .x3 + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ call.resultValid call.writable off 8 fit
  exact ⟨readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.left,
    readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.right,
    readable_block call.modulusEnough call.modulus,
    ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩⟩

end Crypto.Secp256k1.ModSub.ARM64
