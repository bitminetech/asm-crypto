import Proofs.BlsFp6AddStandard.X86Linked
import Proofs.BlsFp2AddStandard.X86Resources
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsFp6AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.X86_64 (Subset)

def left (s : Cpu) : Region := ⟨s.regs.get .rdi, 288⟩
def right (s : Cpu) : Region := ⟨s.regs.get .rsi, 288⟩
def dst (s : Cpu) : Region := ⟨s.regs.get .rdx, 288⟩
def frame (s : Cpu) : Region := ⟨s.regs.get .rsp - 64#64, 64⟩
def outerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def wrapperRegion (base : Val) : Region := ⟨base, 68⟩
def childRegion (sha : Bool) (base : Val) := Crypto.BlsFp2AddStandard.X86_64.wrapperRegion (childBase sha base)
def scalarRegion (sha : Bool) (base : Val) := Crypto.BlsFp2AddStandard.X86_64.scalarRegion sha (childBase sha base)
def pool (sha : Bool) (base : Val) : Region := Crypto.BlsFp2AddStandard.X86_64.pool sha (childBase sha base)

def offset (i : Fin 3) : Nat := 96 * i.val
def lane (r : Region) (i : Fin 3) : Region := regionSlice r (offset i) 96

private theorem lane_fits (i : Fin 3) : offset i + 96 ≤ 288 := by
  have := i.isLt
  unfold offset
  omega

theorem lane_valid {r : Region} (bytes : r.bytes = 288) (valid : r.Valid) (i : Fin 3) :
    (lane r i).Valid :=
  regionSlice_valid r _ _ valid (bytes.symm ▸ lane_fits i)

theorem lane_member {r : Region} (bytes : r.bytes = 288) (valid : r.Valid)
    {i : Fin 3} {p : Val} (inside : (lane r i).Contains p) :
    r.Contains p :=
  regionSlice_inside r _ _ valid (bytes.symm ▸ lane_fits i) p inside

theorem lane_aligned {r : Region} (aligned : r.base.toNat % 8 = 0) (i : Fin 3) :
    (lane r i).base.toNat % 8 = 0 := by
  simp [lane, offset, regionSlice, BitVec.toNat_add, aligned, Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd]

def coefficient (r : Region) (i : Fin 3) (hi : Bool) : Region :=
  Crypto.BlsFp2AddStandard.X86_64.lane (lane r i) hi

def scope (sha : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (childRegion sha base).Contains p ∨ (scalarRegion sha base).Contains p ∨ (pool sha base).Contains p ∨
    (left s).Contains p ∨ (right s).Contains p ∨ (outerLink s).Contains p
  exclusive p := (frame s).Contains p ∨ (dst s).Contains p

structure Call (sha : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  wrapperLoaded : loaded (bytes sha) base cpu
  childLoaded : loaded (Crypto.BlsFp2AddStandard.X86_64.bytes sha) (childBase sha base) cpu
  scalarLoaded : loaded Crypto.BlsFpAdd.StandardImage.x86Instructions
    (Crypto.BlsFp2AddStandard.X86_64.childBase sha (childBase sha base)) cpu
  wrapperExtent : (wrapperRegion base).Valid
  childExtent : (childRegion sha base).Valid
  scalarExtent : (scalarRegion sha base).Valid
  poolExtent : (pool sha base).Valid
  stackExtent : (frame cpu).Valid
  leftExtent : (left cpu).Valid
  rightExtent : (right cpu).Valid
  dstExtent : (dst cpu).Valid
  linkExtent : (outerLink cpu).Valid
  stackNoWrap : 64 ≤ (cpu.regs.get .rsp).toNat
  alignedSP : (cpu.regs.get .rsp).toNat % 16 = 8
  alignedLeft : (left cpu).base.toNat % 8 = 0
  alignedRight : (right cpu).base.toNat % 8 = 0
  alignedOut : (dst cpu).base.toNat % 8 = 0
  canonicalReturn : canonical (cpu.mem.readSize .q (outerLink cpu).base) = true
  outputLeft : (dst cpu).Disjoint (left cpu)
  outputRight : (dst cpu).Disjoint (right cpu)
  outputWrapper : (dst cpu).Disjoint (wrapperRegion base)
  outputChild : (dst cpu).Disjoint (childRegion sha base)
  outputScalar : (dst cpu).Disjoint (scalarRegion sha base)
  outputPool : (dst cpu).Disjoint (pool sha base)
  outputLink : (dst cpu).Disjoint (outerLink cpu)
  stackLeft : (frame cpu).Disjoint (left cpu)
  stackRight : (frame cpu).Disjoint (right cpu)
  stackDst : (frame cpu).Disjoint (dst cpu)
  stackWrapper : (frame cpu).Disjoint (wrapperRegion base)
  stackChild : (frame cpu).Disjoint (childRegion sha base)
  stackScalar : (frame cpu).Disjoint (scalarRegion sha base)
  stackPool : (frame cpu).Disjoint (pool sha base)
  stackLink : (frame cpu).Disjoint (outerLink cpu)
  execWrapper : ∀ p, (wrapperRegion base).Contains p → canonical p = true ∧ authority.executable p
  execChild : ∀ p, (childRegion sha base).Contains p → canonical p = true ∧ authority.executable p
  execScalar : ∀ p, (scalarRegion sha base).Contains p → canonical p = true ∧ authority.executable p
  readLeft : ∀ p, (left cpu).Contains p → canonical p = true ∧ authority.readable p
  readRight : ∀ p, (right cpu).Contains p → canonical p = true ∧ authority.readable p
  readPool : ∀ p, (pool sha base).Contains p → canonical p = true ∧ authority.readable p
  readFrame : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.readable p
  readLink : ∀ p, (outerLink cpu).Contains p → canonical p = true ∧ authority.readable p
  readOut : ∀ p, (dst cpu).Contains p → canonical p = true ∧ authority.readable p
  writeFrame : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOut : ∀ p, (dst cpu).Contains p → canonical p = true ∧ authority.writable p
  modulusMatches : memoryWords cpu (pool sha base).base = modulusWords
  canonicalLeft : ∀ i hi, (memoryWords cpu (coefficient (left cpu) i hi).base).value < modulus
  canonicalRight : ∀ i hi, (memoryWords cpu (coefficient (right cpu) i hi).base).value < modulus

def clipped {sha : Bool} {base : Val} (c : Call sha base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope sha base c.cpu).protected p,
   fun p => c.authority.writable p ∧ (scope sha base c.cpu).exclusive p,
   fun p => c.authority.executable p ∧ ((wrapperRegion base).Contains p ∨ (childRegion sha base).Contains p ∨ (scalarRegion sha base).Contains p)⟩

theorem clipped_scoped {sha : Bool} {base : Val} (c : Call sha base) :
    ScopedAuthority (scope sha base c.cpu) (clipped c) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => by
    rcases h.2 with wrapper | child | scalar
    · exact .inl (.inl wrapper)
    · exact .inl (.inr (.inl child))
    · exact .inl (.inr (.inr (.inl scalar)))⟩

theorem clipped_subset {sha : Bool} {base : Val} (c : Call sha base) : Subset (clipped c) c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem executable_read_only {sha : Bool} {base : Val} (c : Call sha base) (p : Val)
    (exec : (clipped c).executable p) (write : (clipped c).writable p) : False := by
  rcases exec.2 with code | code | code <;> rcases write.2 with work | out
  · exact c.stackWrapper p ⟨work, code⟩
  · exact c.outputWrapper p ⟨out, code⟩
  · exact c.stackChild p ⟨work, code⟩
  · exact c.outputChild p ⟨out, code⟩
  · exact c.stackScalar p ⟨work, code⟩
  · exact c.outputScalar p ⟨out, code⟩

theorem wrapper_code_size (sha : Bool) : Crypto.Keccak256.byteLength (bytes sha) = 68 := by cases sha <;> decide +kernel

theorem wrapper_authority {sha : Bool} {base : Val} (c : Call sha base) :
    Crypto.Poly1305.X86_64.CodeAuthority (bytes sha) base (clipped c) := by
  refine ⟨?_, executable_read_only c⟩
  intro i inside
  rw [wrapper_code_size] at inside
  have held := caller_region_contains_offset _ c.wrapperExtent _ inside
  exact ⟨(c.execWrapper _ held).1, (c.execWrapper _ held).2, .inl held⟩

theorem loaded_authority {sha : Bool} {base : Val} (c : Call sha base) (image : ImageId) :
    CodeAuthority ((family sha base).bytes image) ((family sha base).address image) (clipped c) := by
  refine ⟨?_, executable_read_only c⟩
  cases image with
  | wrapper => exact (wrapper_authority c).code
  | child part =>
    cases part with
    | wrapper =>
      intro i fits
      have size : Crypto.Keccak256.byteLength ((family sha base).bytes (.child .wrapper)) = 41 := by
        change Crypto.Keccak256.byteLength ((family sha 0).bytes (.child .wrapper)) = _
        cases sha <;> decide +kernel
      rw [size] at fits
      have point := caller_region_contains_offset _ c.childExtent i fits
      exact ⟨(c.execChild _ point).1, (c.execChild _ point).2, .inr (.inl point)⟩
    | add =>
      intro i fits
      have size : Crypto.Keccak256.byteLength ((family sha base).bytes (.child .add)) = 185 := by
        change Crypto.Keccak256.byteLength ((family sha 0).bytes (.child .add)) = _
        cases sha <;> decide +kernel
      rw [size] at fits
      have point := caller_region_contains_offset _ c.scalarExtent i fits
      exact ⟨(c.execScalar _ point).1, (c.execScalar _ point).2, .inr (.inr point)⟩

end Crypto.BlsFp6AddStandard.X86_64
