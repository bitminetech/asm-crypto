import Proofs.BlsSecretKey.ARMLinked
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsSecretKey.ARM64

open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.ARM64 (WriteBlock readLimbs)
open Crypto.P256.ModAdd (Word)

def imageRegion (base : Word) : Region := ⟨base, 96⟩
def keyRegion (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def outputRegion (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def modulusRegion (s : State) : Region := ⟨pool s, 32⟩

def scope (base : Word) (s : State) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (keyRegion s).Contains p ∨ (modulusRegion s).Contains p
  exclusive p := (outputRegion s).Contains p

structure Invocation (base : Word) where
  cpu : State
  entry : cpu.pc = base
  live : cpu.status = .Running
  image : (ARM64.image base).CodeLoaded cpu.mem
  imageExtent : (imageRegion base).Valid
  inputExtent : (keyRegion cpu).Valid
  outputExtent : (outputRegion cpu).Valid
  modulusExtent : (modulusRegion cpu).Valid
  keyAligned : (keyRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  tableAligned : (modulusRegion cpu).base.toNat % 8 = 0
  stackAligned : cpu.spAligned = true
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  outputCode : (outputRegion cpu).Disjoint (imageRegion base)
  outputKey : (outputRegion cpu).Disjoint (keyRegion cpu)
  outputModulus : (outputRegion cpu).Disjoint (modulusRegion cpu)
  input : ∀ p, (keyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  constants : ∀ p, (modulusRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writes : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  modulus : readLimbs cpu.mem (pool cpu) = modulusWords
  permissions : ScopedPermissions (scope base cpu) cpu.mem

def Invocation.Environment {base : Word} (call : Invocation base) :=
  BorrowEnvironment (scope base call.cpu) (fun _ => True)

structure SamePublic {base : Word} (a b : Invocation base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  secretKeyAddress : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  scalarAddress : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  returnAddress : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
  acceptance : validKey a.cpu ↔ validKey b.cpu

private theorem word_fits (i : Fin 4) : 8 * i.val + 8 ≤ 32 := by
  have := i.isLt
  omega

theorem Invocation.reads {base : Word} (call : Invocation base) :
    Reads call.cpu.mem (call.cpu.readReg64 .x0) := by
  intro i
  exact caller_region_read _ _ call.inputExtent call.input _ _ (word_fits i)

theorem Invocation.tables {base : Word} (call : Invocation base) : Reads call.cpu.mem (pool call.cpu) := by
  intro i
  exact caller_region_read _ _ call.modulusExtent call.constants _ _ (word_fits i)

theorem Invocation.writable {base : Word} (call : Invocation base) :
    WriteBlock call.cpu.mem (call.cpu.readReg64 .x1) := by
  have words (i : Fin 4) := caller_region_write _ _ call.outputExtent call.writes _ _ (word_fits i)
  exact ⟨by simpa [outputRegion] using words 0, by simpa [outputRegion] using words 1,
    by simpa [outputRegion] using words 2, by simpa [outputRegion] using words 3⟩

end Crypto.BlsSecretKey.ARM64
