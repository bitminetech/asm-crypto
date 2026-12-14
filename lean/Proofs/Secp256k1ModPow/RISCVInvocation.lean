import Proofs.Secp256k1ModPow.RISCVLoopReplay
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants aligned_add)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset allPerm_true_iff)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModMul (Modulus)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)

def stack (s : CPU) : Region := stackRegion (s.reg 2) 240
def spillRegion (s : CPU) : Region := regionSlice (stack s) 128 104
def input (s : CPU) : Region := ⟨s.reg 10, 32⟩
def exponentInput (s : CPU) : Region := ⟨s.reg 11, 32⟩
def configuration (s : CPU) : Region := ⟨s.reg 12, 104⟩
def destination (s : CPU) : Region := ⟨s.reg 13, 32⟩
def codeRegion (base : Addr) (r : Image) : Region :=
  ⟨(imagesAt base).address r, byteLength ((imagesAt base).bytes r) + 2⟩

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ r : Image, (codeRegion base r).Contains p) ∨
    ((input s).Contains p ∨ (exponentInput s).Contains p ∨ (configuration s).Contains p)
  exclusive p := (stack s).Contains p ∨ (destination s).Contains p

structure Readable (m : Arm64.Memory) (r : Region) : Prop where
  extent : r.Valid
  aligned : r.base.toNat % 8 = 0
  bytes : ∀ p, r.Contains p → m.canRead p 1 = true

structure Writable (m : Arm64.Memory) (r : Region) : Prop where
  extent : r.Valid
  aligned : r.base.toNat % 8 = 0
  bytes : ∀ p, r.Contains p → m.canWrite p 1 = true

theorem Readable.window {s : CPU} {r : Region} (h : Readable s.mem r) : ReadWindow s r.base r.bytes := by
  intro off multiple fits
  have offAlign : (BitVec.ofNat 64 off).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
  have align := aligned_add r.base _ h.aligned offAlign
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, align, beq_self_eq_true, Bool.true_and]
  exact caller_region_read s.mem r h.extent h.bytes off 8 fits

theorem Writable.window {s : CPU} {r : Region} (h : Writable s.mem r) : WriteWindow s r.base r.bytes := by
  intro off multiple fits
  have offAlign : (BitVec.ofNat 64 off).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
  have align := aligned_add r.base _ h.aligned offAlign
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, align, beq_self_eq_true, Bool.true_and]
  exact caller_region_write s.mem r h.extent h.bytes off 8 fits

abbrev initialModulus (s : CPU) := (readLimbs s.mem (configuration s).base).value
abbrev initialInverse (s : CPU) := (s.mem.read64 ((configuration s).base + 32#64)).toNat
abbrev initialBase (s : CPU) := (readLimbs s.mem (input s).base).value
abbrev initialExponent (s : CPU) := (readLimbs s.mem (exponentInput s).base).value
abbrev initialOne (s : CPU) := (readLimbs s.mem ((configuration s).base + 40#64)).value

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : Loaded (imagesAt base) cpu.mem
  codeExtent : ∀ r, (codeRegion base r).Valid
  codeAligned : ∀ r, ((imagesAt base).address r).toNat % 2 = 0
  codeExecutable : ∀ r, cpu.mem.canExec (codeRegion base r).base (codeRegion base r).bytes = true
  stackAvailable : 240 ≤ (cpu.reg 2).toNat
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  source : Readable cpu.mem (input cpu)
  exponent : Readable cpu.mem (exponentInput cpu)
  table : Readable cpu.mem (configuration cpu)
  target : Writable cpu.mem (destination cpu)
  stackRead : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackInput : (stack cpu).Disjoint (input cpu)
  stackExponent : (stack cpu).Disjoint (exponentInput cpu)
  stackConfig : (stack cpu).Disjoint (configuration cpu)
  stackTarget : (stack cpu).Disjoint (destination cpu)
  targetInput : (destination cpu).Disjoint (input cpu)
  targetExp : (destination cpu).Disjoint (exponentInput cpu)
  targetConfig : (destination cpu).Disjoint (configuration cpu)
  operands : Modulus (initialModulus cpu) (initialInverse cpu)
  reduced : initialBase cpu < initialModulus cpu
  one : initialOne cpu = encodeMont (initialModulus cpu) 1
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

namespace Invocation
variable {base : Addr} (c : Invocation base)

theorem stack_valid : (stack c.cpu).Valid := stackRegion_valid _ _ c.stackAvailable

theorem stack_aligned : (stack c.cpu).base.toNat % 8 = 0 := by
  have h := Crypto.HMACSHA256.stackRegion_aligned (c.cpu.reg 2) 240 c.stackAligned (by decide) c.stackAvailable
  change (stack c.cpu).base.toNat % 16 = 0 at h
  omega

theorem code_held (r : Image) (p : Nat) (hit : p < byteLength ((imagesAt base).bytes r) + 2) :
    (scopeAt base c.cpu).protected ((imagesAt base).address r + BitVec.ofNat 64 p) :=
  .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeExtent r) p hit⟩)

theorem executable (r : Image) : CodeGrants ((imagesAt base).bytes r) ((imagesAt base).address r) c.cpu := by
  refine ⟨c.codeAligned r, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro j h
  exact (allPerm_true_iff _ _ _ _).mp (c.codeExecutable r) j (by change j < byteLength ((imagesAt base).bytes r) + 2; omega)

end Invocation

end Crypto.Secp256k1.ModPow.RISCV64
