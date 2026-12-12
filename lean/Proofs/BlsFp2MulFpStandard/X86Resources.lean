import Proofs.BlsFp2MulFpStandard.X86Linked
import Proofs.HMACSHA256.RegionSlice
import Proofs.BlsFpMul.X86ADXCall
import Proofs.BlsFp6Mul.X86Authority
import Proofs.BlsFpNeg.X86Equal

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.X86_64 (Subset)

def left (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def right (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def dst (s : Cpu) : Region := ⟨s.regs.get .rdx, 96⟩
def frame (s : Cpu) : Region := ⟨s.regs.get .rsp - 88#64, 88⟩
def outerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def wrapperRegion (base : Val) : Region := ⟨base, 41⟩
def scalarImage (sha : Bool) : ImageId := if sha then .adx else .mul
def scalarRegion (sha : Bool) (base : Val) : Region :=
  ⟨childBase sha base, Crypto.Keccak256.byteLength (imageBytes sha (scalarImage sha))⟩
def pool (sha : Bool) (base : Val) : Region :=
  if sha then Crypto.BlsFpMul.X86_64.ADX.poolRegion (childBase sha base)
  else Crypto.BlsFpMul.X86_64.StandardCall.poolRegion (childBase sha base)

def offset (hi : Bool) : Nat := if hi then 48 else 0
def lane (r : Region) (hi : Bool) : Region := regionSlice r (offset hi) 48

private theorem lane_fits (hi : Bool) : offset hi + 48 ≤ 96 := by cases hi <;> decide

theorem lane_valid {r : Region} (bytes : r.bytes = 96) (valid : r.Valid) (hi : Bool) :
    (lane r hi).Valid :=
  regionSlice_valid r _ _ valid (bytes.symm ▸ lane_fits hi)

theorem lane_member {r : Region} (bytes : r.bytes = 96) (valid : r.Valid)
    {hi : Bool} {p : Val} (inside : (lane r hi).Contains p) :
    r.Contains p :=
  regionSlice_inside r _ _ valid (bytes.symm ▸ lane_fits hi) p inside

theorem lane_aligned {r : Region} (aligned : r.base.toNat % 8 = 0) (hi : Bool) :
    (lane r hi).base.toNat % 8 = 0 := by
  cases hi <;> simp [lane, offset, regionSlice, BitVec.toNat_add, aligned, Nat.add_mod, Nat.mod_mod_of_dvd]

def scope (sha : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (scalarRegion sha base).Contains p ∨ (pool sha base).Contains p ∨
    (left s).Contains p ∨ (right s).Contains p ∨ (outerLink s).Contains p
  exclusive p := (frame s).Contains p ∨ (dst s).Contains p

structure Call (sha : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  wrapperLoaded : loaded (bytes sha) base cpu
  scalarLoaded : loaded (imageBytes sha (scalarImage sha)) (childBase sha base) cpu
  wrapperExtent : (wrapperRegion base).Valid
  scalarExtent : (scalarRegion sha base).Valid
  poolExtent : (pool sha base).Valid
  stackExtent : (frame cpu).Valid
  leftExtent : (left cpu).Valid
  rightExtent : (right cpu).Valid
  dstExtent : (dst cpu).Valid
  linkExtent : (outerLink cpu).Valid
  stackNoWrap : 88 ≤ (cpu.regs.get .rsp).toNat
  alignedSP : (cpu.regs.get .rsp).toNat % 16 = 8
  alignedLeft : (left cpu).base.toNat % 8 = 0
  alignedRight : (right cpu).base.toNat % 8 = 0
  alignedOut : (dst cpu).base.toNat % 8 = 0
  canonicalReturn : canonical (cpu.mem.readSize .q (outerLink cpu).base) = true
  outputLeft : (dst cpu).Disjoint (left cpu)
  outputRight : (dst cpu).Disjoint (right cpu)
  outputWrapper : (dst cpu).Disjoint (wrapperRegion base)
  outputScalar : (dst cpu).Disjoint (scalarRegion sha base)
  outputPool : (dst cpu).Disjoint (pool sha base)
  outputLink : (dst cpu).Disjoint (outerLink cpu)
  stackLeft : (frame cpu).Disjoint (left cpu)
  stackRight : (frame cpu).Disjoint (right cpu)
  stackDst : (frame cpu).Disjoint (dst cpu)
  stackWrapper : (frame cpu).Disjoint (wrapperRegion base)
  stackScalar : (frame cpu).Disjoint (scalarRegion sha base)
  stackPool : (frame cpu).Disjoint (pool sha base)
  stackLink : (frame cpu).Disjoint (outerLink cpu)
  execWrapper : ∀ p, (wrapperRegion base).Contains p → canonical p = true ∧ authority.executable p
  execScalar : ∀ p, (scalarRegion sha base).Contains p → canonical p = true ∧ authority.executable p
  readLeft : ∀ p, (left cpu).Contains p → canonical p = true ∧ authority.readable p
  readRight : ∀ p, (right cpu).Contains p → canonical p = true ∧ authority.readable p
  readPool : ∀ p, (pool sha base).Contains p → canonical p = true ∧ authority.readable p
  readFrame : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.readable p
  readLink : ∀ p, (outerLink cpu).Contains p → canonical p = true ∧ authority.readable p
  writeFrame : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOut : ∀ p, (dst cpu).Contains p → canonical p = true ∧ authority.writable p
  modulusMatches : memoryWords cpu (pool sha base).base = modulusWords
  canonicalLeft : ∀ hi, (memoryWords cpu (lane (left cpu) hi).base).value < modulus
  canonicalRight : (memoryWords cpu (right cpu).base).value < modulus
  alignedPool : (pool sha base).base.toNat % 8 = 0
  inverseMatches : cpu.mem.readSize .q ((pool sha base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def clipped {sha : Bool} {base : Val} (c : Call sha base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope sha base c.cpu).protected p,
   fun p => c.authority.writable p ∧ (scope sha base c.cpu).exclusive p,
   fun p => c.authority.executable p ∧ ((wrapperRegion base).Contains p ∨ (scalarRegion sha base).Contains p)⟩

theorem clipped_scoped {sha : Bool} {base : Val} (c : Call sha base) :
    ScopedAuthority (scope sha base c.cpu) (clipped c) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (h.2.elim Or.inl (fun h => .inr (.inl h)))⟩

theorem clipped_subset {sha : Bool} {base : Val} (c : Call sha base) : Subset (clipped c) c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem executable_read_only {sha : Bool} {base : Val} (c : Call sha base) (p : Val)
    (exec : (clipped c).executable p) (write : (clipped c).writable p) : False := by
  rcases exec.2 with code | code <;> rcases write.2 with work | out
  · exact c.stackWrapper p ⟨work, code⟩
  · exact c.outputWrapper p ⟨out, code⟩
  · exact c.stackScalar p ⟨work, code⟩
  · exact c.outputScalar p ⟨out, code⟩

theorem wrapper_code_size (sha : Bool) : Crypto.Keccak256.byteLength (bytes sha) = 41 := by cases sha <;> decide +kernel

theorem wrapper_authority {sha : Bool} {base : Val} (c : Call sha base) :
    Crypto.Poly1305.X86_64.CodeAuthority (bytes sha) base (clipped c) := by
  refine ⟨?_, executable_read_only c⟩
  intro i inside
  rw [wrapper_code_size] at inside
  have held := caller_region_contains_offset _ c.wrapperExtent _ inside
  exact ⟨(c.execWrapper _ held).1, (c.execWrapper _ held).2, .inl held⟩

theorem scalar_authority {sha : Bool} {base : Val} (c : Call sha base) :
    CodeAuthority (imageBytes sha (scalarImage sha)) (childBase sha base) (clipped c) := by
  refine ⟨?_, executable_read_only c⟩
  intro i inside
  have held := caller_region_contains_offset _ c.scalarExtent _ inside
  exact ⟨(c.execScalar _ held).1, (c.execScalar _ held).2, .inr held⟩

end Crypto.BlsFp2MulFpStandard.X86_64
