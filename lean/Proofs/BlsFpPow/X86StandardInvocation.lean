import Proofs.BlsFpPow.X86StandardFragments
import Proofs.BlsFpMul.X86StandardCall
import Proofs.BlsFpMul.X86ADXCall
import Proofs.BlsFpMul.X86Call
import Proofs.HMACSHA256.RegionSlice
import Proofs.BlsFpPow.Storage

namespace Crypto.BlsFpPow.X86_64.Standard

open Crypto.BlsFpPow.X86_64 (localStack)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg (modulus modulusWords)

def baseArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
def exponentArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def outputArea (s : Cpu) : Region := ⟨s.regs.get .rdx, 48⟩
def returnArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 936
def wrapperArea (accelerated : Bool) (base : Val) : Region := ⟨base, byteLength (instructions accelerated)⟩
def productArea (accelerated : Bool) (base : Val) : Region :=
  if accelerated then Crypto.BlsFpMul.X86_64.ADX.codeRegion (calleeBase true base)
  else Crypto.BlsFpMul.X86_64.StandardCall.codeRegion (calleeBase false base)
def poolArea (accelerated : Bool) (base : Val) : Region :=
  if accelerated then Crypto.BlsFpMul.X86_64.ADX.poolRegion (calleeBase true base)
  else Crypto.BlsFpMul.X86_64.StandardCall.poolRegion (calleeBase false base)
def oneAddress (accelerated : Bool) (base : Val) : Val :=
  base + BitVec.ofInt 64 (if accelerated then Crypto.BlsFpPow.Standard.x86ADXOneDelta else Crypto.BlsFpPow.Standard.x86OneDelta)
def oneArea (accelerated : Bool) (base : Val) : Region := ⟨oneAddress accelerated base, 48⟩
def multiplicationFrame (s : Cpu) : Region := regionSlice (frame s) 0 64
def wrapperFrame (s : Cpu) : Region := regionSlice (frame s) 64 872

abbrev Slot := Fin 17
def slot (s : Cpu) (i : Slot) : Region := regionSlice (frame s) (64 + 48 * i.val) 48

def scope (accelerated : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperArea accelerated base).Contains p ∨ (productArea accelerated base).Contains p ∨ (poolArea accelerated base).Contains p ∨
    (oneArea accelerated base).Contains p ∨ (exponentArea s).Contains p ∨ (returnArea s).Contains p ∨
    ((baseArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (frame s).Contains p ∨ (outputArea s).Contains p

structure Invocation (accelerated : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  active : cpu.ms = none
  image : loaded (instructions accelerated) base cpu
  multiply : if accelerated then Crypto.BlsFpMul.X86_64.ADX.loaded (calleeBase true base) cpu else Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) cpu
  wrapperExtent : (wrapperArea accelerated base).Valid
  productExtent : (productArea accelerated base).Valid
  wrapperRights : CodeAuthority (instructions accelerated) base authority
  productRights : if accelerated then CodeAuthority Crypto.BlsFpMul.Standard.x86ADXInstructions (calleeBase true base) authority else CodeAuthority Crypto.BlsFpMul.Standard.x86Instructions (calleeBase false base) authority
  calleeTarget : canonical (calleeBase accelerated base) = true
  returnTarget : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : 936 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  stackRead : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.writable p
  input : Crypto.BlsFpMul.X86_64.Readable (baseArea cpu) authority
  exponent : Crypto.BlsFpMul.X86_64.Readable (exponentArea cpu) authority
  savedReturn : Crypto.BlsFpMul.X86_64.Readable (returnArea cpu) authority
  one : Crypto.BlsFpMul.X86_64.Readable (oneArea accelerated base) authority
  constants : Crypto.BlsFpMul.X86_64.Readable (poolArea accelerated base) authority
  outputExtent : (outputArea cpu).Valid
  outputWrite : ∀ p, (outputArea cpu).Contains p → canonical p = true ∧ authority.writable p
  outputInput : (outputArea cpu).Disjoint (baseArea cpu)
  stackInput : (frame cpu).Disjoint (baseArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  stackExponent : (frame cpu).Disjoint (exponentArea cpu)
  stackReturn : (frame cpu).Disjoint (returnArea cpu)
  stackOne : (frame cpu).Disjoint (oneArea accelerated base)
  stackPool : (frame cpu).Disjoint (poolArea accelerated base)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  outputReturn : (outputArea cpu).Disjoint (returnArea cpu)
  outputPool : (outputArea cpu).Disjoint (poolArea accelerated base)
  outputOne : (outputArea cpu).Disjoint (oneArea accelerated base)
  inputAligned : (baseArea cpu).base.toNat % 8 = 0
  outputAligned : (outputArea cpu).base.toNat % 8 = 0
  exponentAligned : (exponentArea cpu).base.toNat % 8 = 0
  poolAligned : (poolArea accelerated base).base.toNat % 8 = 0
  oneMatch : (Crypto.BlsFpMul.X86_64.readLimbs cpu.mem (oneArea accelerated base).base).value = montgomeryOne
  poolMatch : if accelerated then Crypto.BlsFpMul.X86_64.ADX.modulusWords cpu (calleeBase true base) = modulusWords else Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu (calleeBase false base) = modulusWords
  inverseMatch : if accelerated then Crypto.BlsFpMul.X86_64.ADX.constantWord cpu (calleeBase true base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse else Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu (calleeBase false base) 48 = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  canonicalInput : (Crypto.BlsFpMul.X86_64.readLimbs cpu.mem (baseArea cpu).base).value < modulus
  permissions : ScopedAuthority (scope accelerated base cpu) authority

theorem Invocation.frame_valid {accelerated : Bool} {base : Val} (c : Invocation accelerated base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem Invocation.wrapper_held {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Nat) (fits : i < byteLength (instructions accelerated)) :
    (scope accelerated base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  .inl (.inl (caller_region_contains_offset _ c.wrapperExtent i fits))

theorem Invocation.callee_held {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Nat)
    (fits : i < (productArea accelerated base).bytes) :
    (scope accelerated base c.cpu).protected ((productArea accelerated base).base + BitVec.ofNat 64 i) :=
  .inl (.inr (.inl (caller_region_contains_offset _ c.productExtent i fits)))

theorem slot_valid {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Slot) : (slot c.cpu i).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 64 + 48 * i.val + 48 ≤ 936; have := i.isLt; omega)

theorem slot_in_frame {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Slot) {p : Val}
    (belongs : (slot c.cpu i).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 64 + 48 * i.val + 48 ≤ 936; have := i.isLt; omega) _ belongs

theorem slot_address (s : Cpu) (i : Slot) : (slot s i).base = localStack s + BitVec.ofNat 64 (48 * i.val) := by
  change (s.regs.get .rsp - 936#64) + BitVec.ofNat 64 (64 + 48 * i.val) =
    s.regs.get .rsp - 48#64 - 824#64 + BitVec.ofNat 64 (48 * i.val)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

theorem slot_separate {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i j : Slot) (order : i.val < j.val) :
    (slot c.cpu i).Disjoint (slot c.cpu j) :=
  regionSlices_disjoint _ _ _ _ _ c.frame_valid (by omega) (by change 64 + 48 * j.val + 48 ≤ 936; have := j.isLt; omega)

end Crypto.BlsFpPow.X86_64.Standard
