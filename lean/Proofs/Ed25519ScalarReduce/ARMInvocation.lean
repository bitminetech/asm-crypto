import Proofs.Ed25519ScalarReduce.ARMCode
import Proofs.Ed25519ScalarReduce.Modulus
import Proofs.Ed25519ScalarMul.ARM64Equal
import Proofs.HMACSHA256.RegionSlice
import Proofs.Ed25519ScalarAdd.ARMEqual

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Ed25519.ScalarMul.ARM64 (Readable)

abbrev Addr := BitVec 64

def inputRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 64⟩
def outputRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def localsRegion (s : Arm64.State) : Region := Crypto.HMACSHA256.stackRegion s.sp 224
def poolRegion (base : Addr) : Region := ⟨base + armModulusDelta, 136⟩

inductive Text where
  | entry | multiply | addition

def Text.region (base : Addr) : Text → Region
  | .entry => ⟨base, 228⟩
  | .multiply => ScalarMul.ARM64.programRegion (base + mulDelta)
  | .addition => Crypto.Ed25519.ScalarAdd.ARM64.programRegion (base + addDelta)

def Text.program (base : Addr) : Text → Arm64.Program
  | .entry => ARM64.program base
  | .multiply => ScalarMul.ARM64.program (base + mulDelta)
  | .addition => Crypto.Ed25519.ScalarAdd.ARM64.program (base + addDelta)

def scopeAt (base : Addr) (s : Arm64.State) : BorrowScope where
  shared p := (∃ text : Text, (text.region base).Contains p) ∨ (poolRegion base).Contains p ∨
    ((inputRegion s).Contains p ∧ ¬ (outputRegion s).Contains p)
  exclusive p := (localsRegion s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Addr) where
  cpu : Arm64.State
  entry : cpu.pc = base
  live : cpu.status = .Running
  code : ∀ text : Text, (text.program base).CodeLoaded cpu.mem
  codeValid : ∀ text : Text, (text.region base).Valid
  pool : Readable (poolRegion base) cpu.mem
  poolWords : ∀ i : Fin 17,
    cpu.mem.read64 ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]!
  input : Readable (inputRegion cpu) cpu.mem
  stack : Readable (localsRegion cpu) cpu.mem
  outputValid : (outputRegion cpu).Valid
  inputOutput : (inputRegion cpu).Disjoint (outputRegion cpu)
  stackWrite : ∀ p, (localsRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackInput : (localsRegion cpu).Disjoint (inputRegion cpu)
  stackOutput : (localsRegion cpu).Disjoint (outputRegion cpu)
  stackPool : (localsRegion cpu).Disjoint (poolRegion base)
  outputPool : (outputRegion cpu).Disjoint (poolRegion base)
  stackCode : ∀ text : Text, (localsRegion cpu).Disjoint (text.region base)
  outputCode : ∀ text : Text, (outputRegion cpu).Disjoint (text.region base)
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  poolAligned : (poolRegion base).base.toNat % 8 = 0

end Crypto.Ed25519.ScalarReduce.ARM64
