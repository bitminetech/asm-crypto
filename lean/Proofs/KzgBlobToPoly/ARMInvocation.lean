import Proofs.KzgBlobToPoly.ARMParser
import Proofs.KzgBlobToPoly.Regions

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State Program)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrFromDigest (radixSquared)

namespace Child
open Crypto.Kzg.FrFromBytes.ARM64 in
export Crypto.Kzg.FrFromBytes.ARM64 (imageAt codeRegion multiplyRegion constantsRegion radixRegion)
end Child

inductive Image where
  | wrapper
  | child (which : Crypto.Kzg.FrFromBytes.ARM64.Image)

def imageAt (base : Word) : Image → Program
  | .wrapper => image base
  | .child which => Child.imageAt (parserBase base) which

def frameArea (s : State) : Region := stackRegion s.sp 224

def inputArea (s : State) (n : Nat) : Region := valuesArea (s.readReg64 .x0) n

def outputArea (s : State) (n : Nat) : Region := valuesArea (s.readReg64 .x2) n

def countArea (s : State) : Region := ⟨s.readReg64 .x1, 8⟩

def countWord (s : State) : Word := s.mem.read64 (countArea s).base

def fixedRegions (base : Word) (s : State) : List Region :=
  [⟨base, 108⟩, Child.codeRegion (parserBase base), Child.multiplyRegion (parserBase base),
   Child.constantsRegion (parserBase base), Child.radixRegion (parserBase base), countArea s]

def scope (base : Word) (s : State) (n : Nat) : BorrowScope where
  shared p := (inputArea s n).Contains p ∨ ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (frameArea s).Contains p ∨ (outputArea s n).Contains p

structure Invocation (base : Word) where
  cpu : State
  n : Nat
  pc : cpu.pc = base
  live : cpu.status = .Running
  count : countWord cpu = BitVec.ofNat 64 n
  countAligned : (countArea cpu).base.toNat % 8 = 0
  loaded : ∀ image, (imageAt base image).CodeLoaded cpu.mem
  stackSpace : 224 ≤ cpu.sp.toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  outputAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  modulusAligned : (Child.constantsRegion (parserBase base)).base.toNat % 8 = 0
  radixAligned : (Child.radixRegion (parserBase base)).base.toNat % 8 = 0
  outputValid : (outputArea cpu n).Valid
  inputValid : (inputArea cpu n).Valid
  fixedValid : ∀ r ∈ fixedRegions base cpu, r.Valid
  stackOutput : (frameArea cpu).Disjoint (outputArea cpu n)
  stackInput : (frameArea cpu).Disjoint (inputArea cpu n)
  outputInput : (outputArea cpu n).Disjoint (inputArea cpu n)
  stackFixed : ∀ r ∈ fixedRegions base cpu, (frameArea cpu).Disjoint r
  outputFixed : ∀ r ∈ fixedRegions base cpu, (outputArea cpu n).Disjoint r
  stackReadable : ∀ p, (frameArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWritable : ∀ p, (frameArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWritable : ∀ p, (outputArea cpu n).Contains p → cpu.mem.canWrite p 1 = true
  inputReadable : ∀ p, (inputArea cpu n).Contains p → cpu.mem.canRead p 1 = true
  fixedReadable : ∀ r ∈ fixedRegions base cpu, ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  radixMatch : (readLimbs cpu.mem (Child.radixRegion (parserBase base)).base).value = radixSquared
  constantsMatch : readLimbs cpu.mem (Child.constantsRegion (parserBase base)).base = modulusWords
  inverseMatch : cpu.mem.read64 ((Child.constantsRegion (parserBase base)).base + 32#64) =
    BitVec.ofNat 64 negInverse

theorem Invocation.frame_valid {base : Word} (c : Invocation base) : (frameArea c.cpu).Valid :=
  stackRegion_valid _ _ c.stackSpace

theorem Invocation.count_fits {base : Word} (c : Invocation base) : c.n < 2 ^ 64 :=
  BlobToPoly.count_fits c.outputValid

end Crypto.Kzg.BlobToPoly.ARM64
