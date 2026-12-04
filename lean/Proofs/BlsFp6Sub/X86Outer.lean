import Proofs.BlsFp6Sub.X86Stages
import Proofs.BlsFp6Sub.NestedMemory

namespace Crypto.BlsFp6Sub.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_memory frame_saved_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

def destination (s : Cpu) : Region := fullRegion (s.regs.get .rdi)
def left (s : Cpu) : Region := fullRegion (s.regs.get .rsi)
def right (s : Cpu) : Region := fullRegion (s.regs.get .rdx)
def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 128#64, 128⟩
def savedArea (s : Cpu) : Region := ⟨savedBase s, 48⟩
def nestedArea (s : Cpu) : Region := ⟨(stack s).base, 72⟩
def nestedScratch (s : Cpu) : Region := ⟨(stack s).base, 64⟩
def nestedLink (s : Cpu) : Region := ⟨(stack s).base + 64#64, 8⟩
def outerLink (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def constants (s : Cpu) : Region :=
  ⟨Crypto.BlsFp2Sub.X86_64.calleeAddr (calleeAddr s.rip) + BitVec.ofNat 64 Crypto.BlsFpSub.x86ModulusOffset, 48⟩

structure Boundary (s : Cpu) : Prop where
  live : s.ms = none
  target : canonical (calleeAddr s.rip) = true
  fpTarget : canonical (Crypto.BlsFp2Sub.X86_64.calleeAddr (calleeAddr s.rip)) = true
  fpReturnLow : canonical (Crypto.BlsFp2Sub.X86_64.resume (calleeAddr s.rip) false) = true
  fpReturnHigh : canonical (Crypto.BlsFp2Sub.X86_64.resume (calleeAddr s.rip) true) = true
  resumeCanonical : ∀ lane, canonical (resume s.rip lane) = true
  returnCanonical : canonical (s.mem.readSize .q (outerLink s).base) = true
  dstValid : (destination s).Valid
  leftValid : (left s).Valid
  rightValid : (right s).Valid
  stackValid : (stack s).Valid
  constantsValid : (constants s).Valid
  outerLinkValid : (outerLink s).Valid
  separateLeft : (stack s).Disjoint (left s)
  separateRight : (stack s).Disjoint (right s)
  separateOutput : (stack s).Disjoint (destination s)
  separateTable : (stack s).Disjoint (constants s)
  separateReturn : (stack s).Disjoint (outerLink s)
  outputTable : (destination s).Disjoint (constants s)
  outputReturn : (destination s).Disjoint (outerLink s)
  aliasLeft : (destination s).base = (left s).base ∨ (destination s).Disjoint (left s)
  aliasRight : (destination s).base = (right s).base ∨ (destination s).Disjoint (right s)
  leftCanonical : ∀ i, (readFp2 (byteView s.mem) (coefficientRegion (left s).base i).base).canonical
  rightCanonical : ∀ i, (readFp2 (byteView s.mem) (coefficientRegion (right s).base i).base).canonical
  modulus : readWords (byteView s.mem) (constants s).base = modulusWords

theorem nested_in_stack (s : Cpu) (p : Val) (inside : (nestedArea s).Contains p) : (stack s).Contains p := by
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 72 at inside
  exact ⟨inside.1, by have high := inside.2; change _ < (stack s).base.toNat + 128; omega⟩

theorem scratch_in_nested (s : Cpu) (p : Val) (inside : (nestedScratch s).Contains p) :
    (nestedArea s).Contains p := by
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 64 at inside
  exact ⟨inside.1, by have high := inside.2; change _ < (stack s).base.toNat + 72; omega⟩

theorem scratch_valid (s : Cpu) (b : Boundary s) : (nestedScratch s).Valid := by
  have fit : (stack s).base.toNat + 128 ≤ 2 ^ 64 := b.stackValid
  change (stack s).base.toNat + 64 ≤ 2 ^ 64
  omega

private theorem nested_link_start (s : Cpu) (b : Boundary s) :
    (nestedLink s).base.toNat = (stack s).base.toNat + 64 := by
  change ((stack s).base + 64#64).toNat = _
  rw [BitVec.toNat_add]
  have fit : (stack s).base.toNat + 128 ≤ 2 ^ 64 := b.stackValid
  exact Nat.mod_eq_of_lt (by change (stack s).base.toNat + 64 < 2 ^ 64; omega)

theorem nested_link_valid (s : Cpu) (b : Boundary s) : (nestedLink s).Valid := by
  change (nestedLink s).base.toNat + 8 ≤ 2 ^ 64
  rw [nested_link_start s b]
  have fit : (stack s).base.toNat + 128 ≤ 2 ^ 64 := b.stackValid
  omega

theorem link_in_nested (s : Cpu) (b : Boundary s) (p : Val)
    (there : (nestedLink s).Contains p) : (nestedArea s).Contains p := by
  change (nestedLink s).base.toNat ≤ p.toNat ∧ p.toNat < (nestedLink s).base.toNat + 8 at there
  rw [nested_link_start s b] at there
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 72
  omega

theorem scratch_link (s : Cpu) (b : Boundary s) : (nestedScratch s).Disjoint (nestedLink s) := by
  intro p ⟨scratch, link⟩
  have high : p.toNat < (stack s).base.toNat + 64 := scratch.2
  have low : (nestedLink s).base.toNat ≤ p.toNat := link.1
  have start := nested_link_start s b
  omega

theorem saved_position (s : Cpu) : (savedArea s).base = (stack s).base + 80#64 := by
  simp [savedArea, savedBase, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem saved_start (s : Cpu) (b : Boundary s) : (savedArea s).base.toNat = (stack s).base.toNat + 80 := by
  rw [saved_position, BitVec.toNat_add]
  have fit : (stack s).base.toNat + 128 ≤ 2 ^ 64 := b.stackValid
  exact Nat.mod_eq_of_lt (by change (stack s).base.toNat + 80 < 2 ^ 64; omega)

theorem saved_valid (s : Cpu) (b : Boundary s) : (savedArea s).Valid := by
  change (savedArea s).base.toNat + 48 ≤ 2 ^ 64
  rw [saved_start s b]
  have fit : (stack s).base.toNat + 128 ≤ 2 ^ 64 := b.stackValid
  omega

theorem saved_in_stack (s : Cpu) (b : Boundary s) (p : Val) (inside : (savedArea s).Contains p) :
    (stack s).Contains p := by
  change (savedArea s).base.toNat ≤ p.toNat ∧ p.toNat < (savedArea s).base.toNat + 48 at inside
  rw [saved_start s b] at inside
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 128
  omega

theorem saved_outside_nested (s : Cpu) (b : Boundary s) (p : Val) (inside : (savedArea s).Contains p) :
    ¬(nestedArea s).Contains p := by
  change (savedArea s).base.toNat ≤ p.toNat ∧ p.toNat < (savedArea s).base.toNat + 48 at inside
  rw [saved_start s b] at inside
  intro hit
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 72 at hit
  omega

theorem reserved_frame (s : Cpu) (b : Boundary s) (p : Val) (outside : ¬(stack s).Contains p) :
    (pushedMemory s 6).read p = s.mem.read p := by
  have gap : 48 ≤ (p - (savedArea s).base).toNat :=
    caller_outside_delta _ (saved_valid s b) p (fun hit => outside (saved_in_stack s b p hit))
  rw [← frame_saved_memory .entry]
  exact frame_saved_outside .entry s p gap

def expectedCoefficient (s : Cpu) (i : Fin 3) : Crypto.BlsFp2Add.Coefficients :=
  Crypto.BlsFp2Sub.subtractCoefficients (readFp2 (byteView s.mem) (coefficientRegion (left s).base i).base)
    (readFp2 (byteView s.mem) (coefficientRegion (right s).base i).base)

structure MemoryProgress (s current : Cpu) (count : Nat) : Prop where
  frame : ∀ p, ¬(nestedArea s).Contains p →
    (∀ i : Fin 3, i.val < count → ¬(coefficientRegion (destination s).base i).Contains p) →
    current.mem.read p = (pushedMemory s 6).read p
  words : ∀ i : Fin 3, i.val < count →
    readFp2 (byteView current.mem) (coefficientRegion (destination s).base i).base = expectedCoefficient s i

theorem clean_before_read (s current : Cpu) (b : Boundary s) (n : Nat)
    (progress : MemoryProgress s current n) (p : Val)
    (awayStack : ¬(stack s).Contains p)
    (awayOutput : ∀ i : Fin 3, i.val < n → ¬(coefficientRegion (destination s).base i).Contains p) :
    current.mem.read p = s.mem.read p :=
  (progress.frame p (fun hit => awayStack (nested_in_stack s p hit)) awayOutput).trans
    (reserved_frame s b p awayStack)

theorem clean_input (s current : Cpu) (b : Boundary s) (i : Fin 3)
    (progress : MemoryProgress s current i.val) (r : Region)
    (valid : r.Valid) (width : r.bytes = 288)
    (apart : (stack s).Disjoint r)
    (overlap : (destination s).base = r.base ∨ (destination s).Disjoint r) :
    readFp2 (byteView current.mem) (coefficientRegion r.base i).base =
      readFp2 (byteView s.mem) (coefficientRegion r.base i).base := by
  have layout : fullRegion r.base = r := by cases r; simp [fullRegion] at width ⊢; omega
  have validFull : (fullRegion r.base).Valid := layout.symm ▸ valid
  apply fp2_bytes_agree _ _ (fp2_boundary validFull i)
  intro p inside
  simp only [byteView, Arm64.Memory.ofFn]
  apply congrArg (fun value => some (none, value))
  apply clean_before_read s current b i.val progress p
  · intro stk
    exact apart p ⟨stk, layout ▸ coefficient_in_full validFull i inside⟩
  · intro j earlier taken
    have different : j ≠ i := fun eq => by rw [eq] at earlier; omega
    apply coefficients_disjoint b.dstValid validFull _ j i different p ⟨taken, inside⟩
    simpa only [layout] using overlap

end Crypto.BlsFp6Sub.X86_64
