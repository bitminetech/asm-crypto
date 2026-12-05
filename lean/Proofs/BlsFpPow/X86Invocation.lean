import Proofs.BlsFpPow.X86Fragments
import Proofs.BlsFpMul.X86Call
import Proofs.HMACSHA256.RegionSlice
import Proofs.BlsFpPow.Storage

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg (modulus modulusWords)

def baseArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def exponentArea (s : Cpu) : Region := ⟨s.regs.get .rdx, 48⟩
def outputArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
def returnArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 936
def wrapperArea (base : Val) : Region := ⟨base, byteLength x86Instructions⟩
def productArea (base : Val) : Region := Crypto.BlsFpMul.X86_64.codeRegion (calleeBase base)
def poolArea (base : Val) : Region := Crypto.BlsFpMul.X86_64.poolRegion (calleeBase base)
def oneArea (base : Val) : Region := ⟨oneAddress base, 48⟩
def multiplicationFrame (s : Cpu) : Region := regionSlice (frame s) 0 64
def wrapperFrame (s : Cpu) : Region := regionSlice (frame s) 64 872

abbrev Slot := Fin 17
def slot (s : Cpu) (i : Slot) : Region := regionSlice (frame s) (64 + 48 * i.val) 48

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperArea base).Contains p ∨ (productArea base).Contains p ∨ (poolArea base).Contains p ∨
    (oneArea base).Contains p ∨ (exponentArea s).Contains p ∨ (returnArea s).Contains p ∨
    ((baseArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (frame s).Contains p ∨ (outputArea s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  active : cpu.ms = none
  image : loaded x86Instructions base cpu
  multiply : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) cpu
  wrapperExtent : (wrapperArea base).Valid
  productExtent : (productArea base).Valid
  wrapperRights : CodeAuthority x86Instructions base authority
  productRights : CodeAuthority Crypto.BlsFpMul.x86Instructions (calleeBase base) authority
  calleeTarget : canonical (calleeBase base) = true
  returnTarget : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : 936 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  stackRead : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.writable p
  input : Crypto.BlsFpMul.X86_64.Readable (baseArea cpu) authority
  exponent : Crypto.BlsFpMul.X86_64.Readable (exponentArea cpu) authority
  savedReturn : Crypto.BlsFpMul.X86_64.Readable (returnArea cpu) authority
  one : Crypto.BlsFpMul.X86_64.Readable (oneArea base) authority
  constants : Crypto.BlsFpMul.X86_64.Readable (poolArea base) authority
  outputExtent : (outputArea cpu).Valid
  outputWrite : ∀ p, (outputArea cpu).Contains p → canonical p = true ∧ authority.writable p
  aliases : (outputArea cpu).base = (baseArea cpu).base ∨ (outputArea cpu).Disjoint (baseArea cpu)
  stackInput : (frame cpu).Disjoint (baseArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  stackExponent : (frame cpu).Disjoint (exponentArea cpu)
  stackReturn : (frame cpu).Disjoint (returnArea cpu)
  stackOne : (frame cpu).Disjoint (oneArea base)
  stackPool : (frame cpu).Disjoint (poolArea base)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  outputReturn : (outputArea cpu).Disjoint (returnArea cpu)
  outputPool : (outputArea cpu).Disjoint (poolArea base)
  outputOne : (outputArea cpu).Disjoint (oneArea base)
  inputAligned : (baseArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea cpu).base.toNat % 8 = 0
  poolAligned : (poolArea base).base.toNat % 8 = 0
  oneMatch : (Crypto.BlsFpMul.X86_64.readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  poolMatch : Crypto.BlsFpMul.X86_64.modulusWords cpu (calleeBase base) = modulusWords
  inverseMatch : Crypto.BlsFpMul.X86_64.constantWord cpu (calleeBase base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  canonicalInput : (Crypto.BlsFpMul.X86_64.readLimbs cpu.mem (baseArea cpu).base).value < modulus
  permissions : ScopedAuthority (scope base cpu) authority

theorem Invocation.frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem Invocation.wrapper_held {base : Val} (c : Invocation base) (i : Nat) (fits : i < byteLength x86Instructions) :
    (scope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  .inl (.inl (caller_region_contains_offset _ c.wrapperExtent i fits))

theorem Invocation.callee_held {base : Val} (c : Invocation base) (i : Nat)
    (fits : i < byteLength Crypto.BlsFpMul.x86Instructions) :
    (scope base c.cpu).protected (calleeBase base + BitVec.ofNat 64 i) :=
  .inl (.inr (.inl (caller_region_contains_offset _ c.productExtent i fits)))

theorem slot_valid {base : Val} (c : Invocation base) (i : Slot) : (slot c.cpu i).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 64 + 48 * i.val + 48 ≤ 936; have := i.isLt; omega)

theorem slot_in_frame {base : Val} (c : Invocation base) (i : Slot) {p : Val}
    (belongs : (slot c.cpu i).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 64 + 48 * i.val + 48 ≤ 936; have := i.isLt; omega) _ belongs

theorem slot_address (s : Cpu) (i : Slot) : (slot s i).base = localStack s + BitVec.ofNat 64 (48 * i.val) := by
  change (s.regs.get .rsp - 936#64) + BitVec.ofNat 64 (64 + 48 * i.val) =
    s.regs.get .rsp - 48#64 - 824#64 + BitVec.ofNat 64 (48 * i.val)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

theorem slot_separate {base : Val} (c : Invocation base) (i j : Slot) (order : i.val < j.val) :
    (slot c.cpu i).Disjoint (slot c.cpu j) :=
  regionSlices_disjoint _ _ _ _ _ c.frame_valid (by omega) (by change 64 + 48 * j.val + 48 ≤ 936; have := j.isLt; omega)

end Crypto.BlsFpPow.X86_64
