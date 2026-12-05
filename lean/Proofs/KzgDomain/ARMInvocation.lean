import Proofs.KzgDomain.ARMWrapper

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Kzg.FrInverse.ARM64 (SaveGrants)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def frame (s : State) := stackRegion s.sp 416
def table (s : State) := Crypto.Kzg.RootsOfUnity.outputRegion (s.readReg64 .x0) 4096
def savedArea (s : State) := regionSlice (frame s) 320 96
def codeRegion (base : Word) : Region := ⟨base, 84⟩

def fixedRegions (base : Word) : List Region :=
  codeRegion base :: Crypto.KzgBitReversal.ARM64.codeRegion (reversalBase base) ::
    Crypto.Kzg.RootsOfUnity.ARM64.fixedRegions (rootsBase base)

def scope (base : Word) (s : State) : BorrowScope where
  shared p := ∃ area ∈ fixedRegions base, area.Contains p
  exclusive p := (frame s).Contains p ∨ (table s).Contains p

structure Invocation (base : Word) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  rootsAlign : (rootsBase base).toNat % 8 = 0
  returnAlign : (s.readReg64 .lr).toNat % 4 = 0
  enoughStack : 416 ≤ s.sp.toNat
  stackAlign : s.sp.toNat % 16 = 0
  tableAlign : (s.readReg64 .x0).toNat % 8 = 0
  tableValid : (table s).Valid
  fixedValid : ∀ r ∈ fixedRegions base, r.Valid
  stackTable : (frame s).Disjoint (table s)
  stackFixed : ∀ r ∈ fixedRegions base, (frame s).Disjoint r
  tableFixed : ∀ r ∈ fixedRegions base, (table s).Disjoint r
  stackRead : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (table s).Contains p → s.mem.canRead p 1 = true
  tableWrite : ∀ p, (table s).Contains p → s.mem.canWrite p 1 = true
  fixedRead : ∀ r ∈ fixedRegions base, ∀ p, r.Contains p → s.mem.canRead p 1 = true
  permissions : ScopedPermissions (scope base s) s.mem
  domainCode : (imageAt base .domain).CodeLoaded s.mem
  reversalCode : (imageAt base .reversal).CodeLoaded s.mem
  rootsCode : ∀ tag, tag = .roots ∨ tag = .fromU64 ∨ tag = .power ∨ tag = .multiply →
    (imageAt base (.roots tag)).CodeLoaded s.mem
  exponentBytes : ∀ i : Fin 4,
    s.mem.readSized .X64 false (Crypto.Kzg.RootsOfUnity.ARM64.exponentAddress (rootsBase base) + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.Kzg.FrPow.limb Crypto.Kzg.RootsOfUnity.modulusMinusOne i.val
  oneBytes : readLimbs s.mem (Crypto.Kzg.RootsOfUnity.ARM64.oneTableAddress (rootsBase base)) = Crypto.Kzg.FrInverse.oneWords
  powerOneBytes :
    readLimbs s.mem (Crypto.Kzg.FrInverse.ARM64.linkedOne
      (Crypto.Kzg.RootsOfUnity.ARM64.powerAnchor (rootsBase base))).base = Crypto.Kzg.FrInverse.oneWords
  radixBytes : (readLimbs s.mem (Crypto.Kzg.FrFromU64.ARM64.radixRegion
    (Crypto.Kzg.RootsOfUnity.ARM64.fromU64Base (rootsBase base))).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulusBytes : readLimbs s.mem (Crypto.Kzg.FrMul.ARM64.modulusRegion
    (Crypto.Kzg.RootsOfUnity.ARM64.multiplyBase (rootsBase base))).base = Crypto.Kzg.FrSub.modulusWords
  inverseBytes : s.mem.read64 ((Crypto.Kzg.FrMul.ARM64.modulusRegion
    (Crypto.Kzg.RootsOfUnity.ARM64.multiplyBase (rootsBase base))).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

theorem Invocation.frame_valid {base : Word} {s : State} (c : Invocation base s) :
    (frame s).Valid := stackRegion_valid _ _ c.enoughStack

theorem saved_base (s : State) : (savedArea s).base = localStack s := by
  unfold savedArea frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem roots_stack {s entry : State} (stack : entry.sp = localStack s) :
    Crypto.Kzg.RootsOfUnity.ARM64.frameArea entry = regionSlice (frame s) 0 320 := by
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨entry.sp - 320#64, 320⟩ : Region) = ⟨s.sp - 416#64, 320⟩
  rw [stack, localStack, BitVec.sub_sub]
  rfl

theorem local_aligned {base : Word} {s : State} (c : Invocation base s) : (localStack s).toNat % 16 = 0 := by
  have room := c.enoughStack
  rw [localStack, BitVec.toNat_sub_of_le (by change 96 ≤ s.sp.toNat; omega)]
  change (s.sp.toNat - 96) % 16 = 0
  have entry := c.stackAlign
  omega

theorem Invocation.saves {base : Word} {s : State} (c : Invocation base s) : SaveGrants s := by
  have entry : s.spAligned = true := by
    simp [Arm64.State.spAligned, Crypto.Kzg.RootsOfUnity.ARM64.aligned_mask c.stackAlign]
  have localMask := Crypto.Kzg.RootsOfUnity.ARM64.aligned_mask (local_aligned c)
  refine ⟨entry, localMask, ?_⟩
  intro i
  change s.mem.canWrite (localStack s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  rw [← saved_base]
  have fits : 320 + 96 ≤ (frame s).bytes := by change 416 ≤ 416; decide
  have inside := regionSlice_inside _ _ _ c.frame_valid fits
  exact caller_region_write _ _ (regionSlice_valid _ _ _ c.frame_valid fits)
    (fun p hit => c.stackWrite p (inside p hit)) _ _
    (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

end Crypto.Kzg.Domain.ARM64
