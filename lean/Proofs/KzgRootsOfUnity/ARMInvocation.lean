import Proofs.KzgRootsOfUnity.ARMPrelude
import Proofs.KzgRootsOfUnity.ARMEnter
import Proofs.KzgRootsOfUnity.ARMFirst
import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.Baseline (Region BorrowScope)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.Kzg.FrPow (limb)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrFromU64 (radixSquared)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def frameArea (s : State) : Region := stackRegion s.sp 320
def rootCodeRegion (base : Word) : Region := ⟨base, 240⟩
def exponentPool (base : Word) : Region := ⟨exponentAddress base, 32⟩
def rootOnePool (base : Word) : Region := ⟨oneTableAddress base, 32⟩

def fixedRegions (base : Word) : List Region :=
  [rootCodeRegion base,
   Crypto.Kzg.FrFromU64.ARM64.codeRegion (fromU64Base base),
   Crypto.Kzg.FrInverse.ARM64.powerCode (powerAnchor base),
   Crypto.Kzg.FrMul.ARM64.programRegion (multiplyBase base),
   Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base),
   Crypto.Kzg.FrFromU64.ARM64.radixRegion (fromU64Base base),
   Crypto.Kzg.FrInverse.ARM64.linkedOne (powerAnchor base),
   exponentPool base, rootOnePool base]

def scope (base : Word) (s : State) (order : Nat) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions base, r.Contains p
  exclusive p := (frameArea s).Contains p ∨ (outputRegion (s.readReg64 .x0) order).Contains p

structure Invocation (base : Word) (s : State) (order : Nat) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  publicOrder : ValidOrder order
  input : s.readReg64 .x1 = BitVec.ofNat 64 order
  loaded : ∀ tag, tag = Code.roots ∨ tag = Code.fromU64 ∨ tag = Code.power ∨ tag = Code.multiply →
    (imageAt base tag).CodeLoaded s.mem
  enoughStack : 320 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  linkAlignment : (s.readReg64 .lr).toNat % 4 = 0
  outputAlignment : (s.readReg64 .x0).toNat % 8 = 0
  sourceAlignment : base.toNat % 8 = 0
  destinationValid : (outputRegion (s.readReg64 .x0) order).Valid
  localSeparate : (frameArea s).Disjoint (outputRegion (s.readReg64 .x0) order)
  stackFixed : ∀ region ∈ fixedRegions base, (frameArea s).Disjoint region
  outputFixed : ∀ region ∈ fixedRegions base, (outputRegion (s.readReg64 .x0) order).Disjoint region
  validFixed : ∀ region ∈ fixedRegions base, region.Valid
  stackRead : ∀ p, (frameArea s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frameArea s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (outputRegion (s.readReg64 .x0) order).Contains p → s.mem.canRead p 1 = true
  tableWrite : ∀ p, (outputRegion (s.readReg64 .x0) order).Contains p → s.mem.canWrite p 1 = true
  literalRead : ∀ region ∈ fixedRegions base, ∀ p, region.Contains p → s.mem.canRead p 1 = true
  exponentBytes : ∀ i : Fin 4,
    s.mem.readSized .X64 false (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) =
      limb modulusMinusOne i.val
  tableOneBytes : readLimbs s.mem (oneTableAddress base) = oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrInverse.ARM64.linkedOne (powerAnchor base)).base = oneWords
  radixBytes : (readLimbs s.mem (Crypto.Kzg.FrFromU64.ARM64.radixRegion (fromU64Base base)).base).value = radixSquared
  modulusBytes : readLimbs s.mem (Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base)).base = modulusWords
  inverseBytes : s.mem.read64 ((Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base)).base + 32#64) =
    BitVec.ofNat 64 negInverse
  permissions : ScopedPermissions (scope base s order) s.mem

theorem Invocation.frameValid {base : Word} {s : State} {order : Nat} (a : Invocation base s order) :
    (frameArea s).Valid :=
  stackRegion_valid _ _ a.enoughStack

theorem lower_power_area (s : State) :
    regionSlice (frameArea s) 0 160 = stackRegion (locals s) 160 := by
  rw [frameArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 320#64, 160⟩ : Region) = ⟨s.sp - 160#64 - 160#64, 160⟩
  rw [BitVec.sub_sub]
  rfl

theorem lower_generator_area (s : State) :
    regionSlice (frameArea s) 32 128 = stackRegion (locals s) 128 := by
  rw [frameArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 288#64, 128⟩ : Region) = ⟨s.sp - 160#64 - 128#64, 128⟩
  rw [BitVec.sub_sub]
  rfl

theorem saved_area (s : State) :
    regionSlice (frameArea s) 224 96 = stackRegion s.sp 96 := by
  rw [frameArea, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem scratch_exponent (s : State) :
    regionSlice (frameArea s) 160 32 = ⟨locals s, 32⟩ := by
  rw [frameArea, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem scratch_argument (s : State) :
    regionSlice (frameArea s) 192 32 = ⟨locals s + 32#64, 32⟩ := by
  rw [frameArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 128#64, 32⟩ : Region) = ⟨s.sp - 160#64 + 32#64, 32⟩
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Crypto.Kzg.RootsOfUnity.ARM64
