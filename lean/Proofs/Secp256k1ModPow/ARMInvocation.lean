import Proofs.Secp256k1ModPow.ARMReady
import Proofs.Secp256k1ModPow.ARMLinked
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.P256.ModPow (encodeMont)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid stackRegion_slice
  stackRegion_aligned regionSlices_disjoint disjoint_subsets readGrant_slice writeGrant_slice)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.ModMul (Modulus)

def stack (s : Arm64.State) : Region := stackRegion s.sp 192

def saveArea (s : Arm64.State) : Region := regionSlice (stack s) 96 96

def leftInput (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩

def publicInput (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩

def constants (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 104⟩

def destination (s : Arm64.State) : Region := ⟨s.readReg64 .x3, 32⟩

def wrapperCode (base : Word) : Region := ⟨base, 244⟩

def multiplierCode (base : Word) : Region := Crypto.Ed25519.ScalarMul.ARM64.programRegion (multiplyBase base)

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (wrapperCode base).Contains p ∨ (multiplierCode base).Contains p ∨
    ((leftInput s).Contains p ∨ (publicInput s).Contains p ∨ (constants s).Contains p)
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

abbrev modulusValue (s : Arm64.State) := (readLimbs s.mem (s.readReg64 .x2)).value
abbrev inverseWord (s : Arm64.State) := (s.mem.read64 (s.readReg64 .x2 + 32#64)).toNat
abbrev exponentInput (s : Arm64.State) := (readLimbs s.mem (s.readReg64 .x1)).value
abbrev originalBase (s : Arm64.State) := (baseInput s).value

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  alive : cpu.status = .Running
  code : (imageAt base .exponentiate).CodeLoaded cpu.mem
  child : (imageAt base .multiply).CodeLoaded cpu.mem
  validCode : (wrapperCode base).Valid
  validChild : (multiplierCode base).Valid
  stackSize : 192 ≤ cpu.sp.toNat
  stackAlignment : cpu.sp.toNat % 16 = 0
  returnAlignment : (cpu.readReg64 .lr).toNat % 4 = 0
  baseAlignment : (leftInput cpu).base.toNat % 8 = 0
  exponentAlignment : (publicInput cpu).base.toNat % 8 = 0
  tableAlignment : (constants cpu).base.toNat % 8 = 0
  outputAlignment : (destination cpu).base.toNat % 8 = 0
  baseValid : (leftInput cpu).Valid
  exponentValid : (publicInput cpu).Valid
  tableValid : (constants cpu).Valid
  outputValid : (destination cpu).Valid
  stackBase : (stack cpu).Disjoint (leftInput cpu)
  stackExponent : (stack cpu).Disjoint (publicInput cpu)
  stackTable : (stack cpu).Disjoint (constants cpu)
  stackOutput : (stack cpu).Disjoint (destination cpu)
  stackCode : (stack cpu).Disjoint (wrapperCode base)
  stackChild : (stack cpu).Disjoint (multiplierCode base)
  outputBase : (destination cpu).Disjoint (leftInput cpu)
  outputExponent : (destination cpu).Disjoint (publicInput cpu)
  outputTable : (destination cpu).Disjoint (constants cpu)
  outputCode : (destination cpu).Disjoint (wrapperCode base)
  outputChild : (destination cpu).Disjoint (multiplierCode base)
  stackRead : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  baseRead : ∀ p, (leftInput cpu).Contains p → cpu.mem.canRead p 1 = true
  expRead : ∀ p, (publicInput cpu).Contains p → cpu.mem.canRead p 1 = true
  tableRead : ∀ p, (constants cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (destination cpu).Contains p → cpu.mem.canWrite p 1 = true
  modulo : Modulus (modulusValue cpu) (inverseWord cpu)
  baseReduced : originalBase cpu < modulusValue cpu
  tableOne : (readLimbs cpu.mem (cpu.readReg64 .x2 + 40#64)).value = encodeMont (modulusValue cpu) 1
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

theorem mask_aligned (p : Word) (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, aligned]
  rfl

theorem frame_base (s : Arm64.State) : (saveArea s).base = s.sp - 96#64 := by
  change (regionSlice (stackRegion s.sp 192) 96 96).base = _
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem Invocation.stackValid {base : Word} (c : Invocation base) : (stack c.cpu).Valid :=
  stackRegion_valid _ _ c.stackSize

theorem Invocation.saveValid {base : Word} (c : Invocation base) : (saveArea c.cpu).Valid :=
  regionSlice_valid _ 96 96 c.stackValid (by change 192 ≤ 192; exact Nat.le_refl _)

theorem Invocation.savedWrites {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← frame_base]
  have width : 8 * i.val + 8 ≤ (saveArea c.cpu).bytes := by
    change 8 * i.val + 8 ≤ 96
    have := i.isLt
    omega
  exact caller_region_write _ _ c.saveValid
    (writeGrant_slice _ _ 96 96 c.stackValid (by change 192 ≤ 192; exact Nat.le_refl _) c.stackWrite) _ _ width

theorem Invocation.open_frame {base : Word} (c : Invocation base) : Opened c.cpu (opened c.cpu) := by
  have orig : c.cpu.spAligned = true := by
    change (c.cpu.sp &&& 15#64 == 0#64) = true
    rw [mask_aligned _ c.stackAlignment]
    rfl
  have stackAligned := stackRegion_aligned c.cpu.sp 96 c.stackAlignment (by decide) (by have := c.stackSize; omega)
  exact opened_effect c.cpu orig (mask_aligned _ stackAligned) c.savedWrites

theorem readable_block (m : Arm64.Memory) (r : Region) (off : Nat) (valid : r.Valid)
    (grant : ∀ p, r.Contains p → m.canRead p 1 = true) (bound : off + 32 ≤ r.bytes) :
    ReadBlock m (r.base + BitVec.ofNat 64 off) := by
  have word (i : Nat) (inside : i + 8 ≤ 32) := caller_region_read m r valid grant (off + i) 8 (by omega)
  have a := word 0 (by decide)
  rw [Nat.add_zero] at a
  exact ⟨a, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using word 8 (by decide),
    by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using word 16 (by decide),
    by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using word 24 (by decide)⟩

theorem writable_block (m : Arm64.Memory) (r : Region) (off : Nat) (valid : r.Valid)
    (grant : ∀ p, r.Contains p → m.canWrite p 1 = true) (bound : off + 32 ≤ r.bytes) :
    WriteBlock m (r.base + BitVec.ofNat 64 off) := by
  have word (i : Nat) (inside : i + 8 ≤ 32) := caller_region_write m r valid grant (off + i) 8 (by omega)
  have a := word 0 (by decide)
  rw [Nat.add_zero] at a
  exact ⟨a, by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using word 8 (by decide),
    by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using word 16 (by decide),
    by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using word 24 (by decide)⟩

end Crypto.Secp256k1.ModPow.ARM64
