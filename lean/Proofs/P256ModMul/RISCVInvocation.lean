import Proofs.P256ModMul.RISCVGrants
import Proofs.P256ModMul.RISCVFrame
import Proofs.P256ModMul.RISCVTrace
import Proofs.P256ModMul.RISCVSail

namespace Crypto.P256.ModMul.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.RISCV64 (CPU Addr Memory Access Width MemorySchedule)

def codeRegion (base : Addr) : Region := ⟨base, byteLength instructions + 2⟩

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨
    (((leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (constantRegion s).Contains p) ∧
      ¬(resultRegion s).Contains p)
  exclusive p := (resultRegion s).Contains p ∨ (stackRegion s).Contains p

structure Invocation (base : Addr) (requireReducedLeft : Bool := true) where
  cpu : CPU
  pc : cpu.pc = base
  code : loaded instructions base cpu
  codeValid : (codeRegion base).Valid
  codeAlign : base.toNat % 2 = 0
  executable : cpu.mem.canExec base (codeRegion base).bytes = true
  regions : Footprints cpu
  separated : ∀ p, (scope base cpu).exclusive p → ¬ (scope base cpu).shared p
  stackAlign : (cpu.reg 2).toNat % 16 = 0
  linkAlign : (cpu.reg 1).toNat % 2 = 0
  leftAlign : (leftRegion cpu).base.toNat % 8 = 0
  rightAlign : (rightRegion cpu).base.toNat % 8 = 0
  resultAlign : (resultRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantRegion cpu).base.toNat % 8 = 0
  permissions : ScopedPermissions (scope base cpu) cpu.mem
  leftRead : ∀ p, (leftRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  rightRead : ∀ p, (rightRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  constantsRead : ∀ p, (constantRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  resultWrite : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackRead : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constants : Modulus (readLimbs cpu.mem (cpu.reg 13)).value (cpu.mem.read64 (cpu.reg 13 + 32#64)).toNat
  leftBound : requireReducedLeft = true → (readLimbs cpu.mem (cpu.reg 11)).value < (readLimbs cpu.mem (cpu.reg 13)).value
  rightBound : (readLimbs cpu.mem (cpu.reg 12)).value < (readLimbs cpu.mem (cpu.reg 13)).value

structure Invocation.Environment {requireReducedLeft : Bool} {base : Addr} (call : Invocation base requireReducedLeft) where
  schedule : MemorySchedule (scope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base call.cpu) (event tick state)

private theorem aligned_window (start : Addr) (off : Nat) (startAligned : start.toNat % 8 = 0)
    (offsetAligned : off % 8 = 0) : (start + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem read_grant (m : Crypto.RISCV64.Memory) (r : Region) (valid : r.Valid) (baseAligned : r.base.toNat % 8 = 0)
    (read : ∀ p, r.Contains p → m.canRead p 1 = true) (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_window r.base off baseAligned aligned, caller_region_read _ _ valid read off 8 fits⟩

private theorem write_grant (m : Crypto.RISCV64.Memory) (r : Region) (valid : r.Valid) (baseAligned : r.base.toNat % 8 = 0)
    (write : ∀ p, r.Contains p → m.canWrite p 1 = true) (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_window r.base off baseAligned aligned, caller_region_write _ _ valid write off 8 fits⟩

theorem Invocation.data {requireReducedLeft : Bool} {base : Addr} (c : Invocation base requireReducedLeft) : CallGrants c.cpu := by
  have sp : (stackRegion c.cpu).base.toNat % 8 = 0 := by
    change (c.cpu.reg 2 - 32#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    have align := c.stackAlign
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
    omega
  constructor
  · exact read_grant _ _ c.regions.left c.leftAlign c.leftRead
  · exact read_grant _ _ c.regions.right c.rightAlign c.rightRead
  · exact read_grant _ _ c.regions.constants c.constantsAlign c.constantsRead
  · exact write_grant _ _ c.regions.result c.resultAlign c.resultWrite
  · intro off align fits
    exact read_grant _ _ c.regions.stack sp c.stackRead off align fits
  · intro off align fits
    exact write_grant _ _ c.regions.stack sp c.stackWrite off align fits

theorem Invocation.inputs {requireReducedLeft : Bool} {base : Addr} (c : Invocation base requireReducedLeft) : Inputs c.cpu := by
  have table := load_limbs_outside c.cpu c.regions.stack (constantRegion c.cpu) c.regions.constants
    c.regions.constantsSeparate (by change 32 ≤ 40; decide)
  have left := load_limbs_outside c.cpu c.regions.stack (leftRegion c.cpu) c.regions.left
    c.regions.leftSeparate (by change 32 ≤ 32; decide)
  have right := load_limbs_outside c.cpu c.regions.stack (rightRegion c.cpu) c.regions.right
    c.regions.rightSeparate (by change 32 ≤ 32; decide)
  have inv := read_outside_stack c.cpu c.regions.stack (constantRegion c.cpu) c.regions.constants
    c.regions.constantsSeparate 32 (by change 40 ≤ 40; decide)
  change readLimbs (savedMemory c.cpu) (c.cpu.reg 13) = _ at table
  change readLimbs (savedMemory c.cpu) (c.cpu.reg 11) = _ at left
  change readLimbs (savedMemory c.cpu) (c.cpu.reg 12) = _ at right
  change (savedMemory c.cpu).read64 (c.cpu.reg 13 + 32#64) = _ at inv
  constructor
  · simpa only [initialModulus, initialInverse, table, inv] using c.constants
  · simpa only [initialRight, initialModulus, right, table] using c.rightBound

theorem Invocation.code_borrowed {requireReducedLeft : Bool} {base : Addr} (c : Invocation base requireReducedLeft) (i : Nat)
    (fits : i < (codeRegion base).bytes) : (scope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  .inl (.inl (caller_region_contains_offset _ c.codeValid i fits))

end Crypto.P256.ModMul.RISCV64
