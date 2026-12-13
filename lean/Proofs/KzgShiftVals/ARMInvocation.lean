import Proofs.KzgShiftVals.ARMCode
import Proofs.KzgShiftVals.Regions
import Proofs.KzgShiftVals.Arithmetic
import Proofs.KzgFrMul.ARMEqual
import Proofs.KzgFrInverse.Literals

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64 (State Program)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrInverse (oneWords)

inductive Image where
  | shift | multiply

def imageAt (base : Word) : Image → Program
  | .shift => image base
  | .multiply => Crypto.Kzg.FrMul.ARM64.program (multiplyBase base)

def frameArea (s : State) : Region := stackRegion s.sp 160

def countArea (s : State) : Region := ⟨s.readReg64 .x1, 8⟩

def factorArea (s : State) : Region := ⟨s.readReg64 .x2, 32⟩

def localPower (s : State) : Region := ⟨(frameArea s).base, 32⟩

def literalArea (base : Word) : Region := ⟨base + BitVec.ofNat 64 arm64OneOffset, 32⟩

def fixedRegions (base : Word) : List Region :=
  [⟨base, 192⟩, Crypto.Kzg.FrMul.ARM64.programRegion (multiplyBase base),
   Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base), literalArea base]

def scope (base : Word) (s : State) (n : Nat) : BorrowScope where
  shared p := ((factorArea s).Contains p ∨ (countArea s).Contains p) ∨ ∃ r ∈ fixedRegions base, r.Contains p
  exclusive p := (frameArea s).Contains p ∨ (valuesArea (s.readReg64 .x0) n).Contains p

structure Invocation (base : Word) where
  cpu : State
  n : Nat
  pc : cpu.pc = base
  live : cpu.status = .Running
  count : cpu.mem.read64 (countArea cpu).base = BitVec.ofNat 64 n
  loaded : ∀ image, (imageAt base image).CodeLoaded cpu.mem
  stackSpace : 160 ≤ cpu.sp.toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  valuesAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  factorAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  modulusAligned : (Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base)).base.toNat % 8 = 0
  literalAligned : (literalArea base).base.toNat % 8 = 0
  valuesValid : (valuesArea (cpu.readReg64 .x0) n).Valid
  countAligned : (countArea cpu).base.toNat % 8 = 0
  countValid : (countArea cpu).Valid
  countReadable : ∀ p, (countArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackCount : (frameArea cpu).Disjoint (countArea cpu)
  valuesCount : (valuesArea (cpu.readReg64 .x0) n).Disjoint (countArea cpu)
  factorValid : (factorArea cpu).Valid
  fixedValid : ∀ r ∈ fixedRegions base, r.Valid
  stackValues : (frameArea cpu).Disjoint (valuesArea (cpu.readReg64 .x0) n)
  stackFactor : (frameArea cpu).Disjoint (factorArea cpu)
  valuesFactor : (valuesArea (cpu.readReg64 .x0) n).Disjoint (factorArea cpu)
  stackFixed : ∀ r ∈ fixedRegions base, (frameArea cpu).Disjoint r
  valuesFixed : ∀ r ∈ fixedRegions base, (valuesArea (cpu.readReg64 .x0) n).Disjoint r
  stackReadable : ∀ p, (frameArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWritable : ∀ p, (frameArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  valuesReadable : ∀ p, (valuesArea (cpu.readReg64 .x0) n).Contains p → cpu.mem.canRead p 1 = true
  valuesWritable : ∀ p, (valuesArea (cpu.readReg64 .x0) n).Contains p → cpu.mem.canWrite p 1 = true
  factorReadable : ∀ p, (factorArea cpu).Contains p → cpu.mem.canRead p 1 = true
  fixedReadable : ∀ r ∈ fixedRegions base, ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  factorCanonical : (readLimbs cpu.mem (factorArea cpu).base).value < modulus
  valuesCanonical : ∀ i < n, (readLimbs cpu.mem (valueArea (cpu.readReg64 .x0) n i).base).value < modulus
  literalOne : readLimbs cpu.mem (literalArea base).base = oneWords
  modulusMatch : readLimbs cpu.mem (Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base)).base = modulusWords
  inverseMatch : cpu.mem.read64 ((Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base)).base + 32#64) =
    BitVec.ofNat 64 negInverse

theorem Invocation.frame_valid {base : Word} (c : Invocation base) : (frameArea c.cpu).Valid :=
  stackRegion_valid _ _ c.stackSpace

theorem Invocation.count_fits {base : Word} (c : Invocation base) : c.n < 2 ^ 64 :=
  ShiftVals.count_fits c.valuesValid

end Crypto.Kzg.ShiftVals.ARM64
