import Proofs.BlsFpSqrt.RISCVStandardLinked
import Proofs.BlsFpPow.RISCVStandardAuthority
import Reference.BlsFpSqrt

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def inputArea (s : CPU) : Region := ⟨s.reg 10#5, 48⟩
def outputArea (s : CPU) : Region := ⟨s.reg 11#5, 48⟩
def frame (s : CPU) : Region := stackRegion (s.reg 2#5) 1216
def candidateArea (s : CPU) : Region := regionSlice (frame s) 1008 48
def squareArea (s : CPU) : Region := regionSlice (frame s) 1056 48
def savedArea (s : CPU) : Region := regionSlice (frame s) 1104 104
def exponentArea (base : Addr) : Region := ⟨base + BitVec.ofNat 64 Crypto.BlsFpSqrt.Standard.riscvExponentDelta, 48⟩
def poolArea (base : Addr) : Region := ⟨calleeBase base 1 + BitVec.ofNat 64 Crypto.BlsFpMul.Standard.riscvModulusOffset, 56⟩
def oneArea (base : Addr) : Region := Crypto.BlsFpPow.RISCV64.Standard.oneArea (calleeBase base 0)
def imageArea (base : Addr) (i : Image) : Region := ⟨i.address base, byteLength i.bytes + 2⟩
def powerArea (base : Addr) : Region := Crypto.BlsFpPow.RISCV64.Standard.wrapperArea (calleeBase base 0)

def inputValue (s : CPU) := (readLimbs s.mem (inputArea s).base).value
def accepted (s : CPU) := (reference (inputValue s)).isSome

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (∃ i, (imageArea base i).Contains p) ∨ (powerArea base).Contains p ∨
    (exponentArea base).Contains p ∨ (poolArea base).Contains p ∨ (oneArea base).Contains p ∨
    ((inputArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  codeAligned : base.toNat % 2 = 0
  image : ∀ (i : Image), loaded i.bytes (i.address base) cpu
  imagePlacement : ∀ (i : Image), ChunkCodePlacement i.bytes (i.address base) cpu.mem
  powerImage : Crypto.BlsFpPow.RISCV64.Standard.Code (calleeBase base 0) cpu
  powerPlacement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions (calleeBase base 0) cpu.mem
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1216 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (frame cpu).base 1216
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  literal : Window (exponentArea base)
  pool : Window (poolArea base)
  one : Window (oneArea base)
  aliases : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  inputRead : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  exponentRead : ∀ p, (exponentArea base).Contains p → cpu.mem.canRead p 1 = true
  oneRead : ∀ p, (oneArea base).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  exponentMatch : (readLimbs cpu.mem (exponentArea base).base).value = exponent
  oneMatch : (readLimbs cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputReduced : inputValue cpu < modulus
  permissions : ScopedPermissions (scope base cpu) cpu.mem

theorem Invocation.frame_valid {base : Addr} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem candidate_address (s : CPU) : (candidateArea s).base = s.reg 2#5 - 208#64 := by
  change s.reg 2#5 - 1216#64 + 1008#64 = s.reg 2#5 - 208#64
  bv_omega

theorem child_base (base : Addr) :
    Crypto.BlsFpPow.RISCV64.Standard.calleeBase (calleeBase base 0) = calleeBase base 1 := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.calleeBase calleeBase
  rw [BitVec.add_assoc]
  rfl

theorem Invocation.placement {base : Addr} (c : Invocation base)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1) : Placement base (scope base c.cpu) := by
  refine ⟨?_, ⟨?_, ?_⟩, ram⟩
  · intro i j fits
    exact .inl (.inl ⟨i, caller_region_contains_offset (imageArea base i) (c.imagePlacement i).window.noWrap j fits⟩)
  · intro j fits
    exact .inl (.inr (.inl (caller_region_contains_offset (powerArea base) c.powerPlacement.window.noWrap j fits)))
  · intro j fits
    rw [child_base]
    exact .inl (.inl ⟨Image.multiply,
      caller_region_contains_offset (imageArea base .multiply) (c.imagePlacement .multiply).window.noWrap j fits⟩)

end Crypto.BlsFpSqrt.RISCV64.Standard
