import Proofs.BlsFp2Square.ARMEntry
import Proofs.BlsFp2Square.ARMLeaf

namespace Crypto.BlsFp2Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp2Mul (fieldRegion pairRegion temporaryRegion coeff_valid coeff_inside)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def stack (s : Arm64.State) : Region := ⟨s.sp - 320#64, 320⟩
def saveRegion (s : Arm64.State) : Region := slice (stack s) 224 96

def imageRegion (base : Word) (i : Image) : Region :=
  match i with
  | .wrapper => ⟨base, 152⟩
  | .addition => ⟨base + BitVec.ofInt 64 arm64AddDelta, 136⟩
  | .subtract => ⟨base + BitVec.ofInt 64 arm64SubDelta, 132⟩
  | .multiply => Crypto.BlsFpMul.ARM64.imageRegion (base + BitVec.ofInt 64 arm64MulDelta)

def constants (base : Word) : Region :=
  Crypto.BlsFpMul.ARM64.modulusRegion (base + BitVec.ofInt 64 arm64MulDelta)

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image : Image, (imageRegion base image).Contains p) ∨ (constants base).Contains p ∨
    ((pairRegion (layout s).input).Contains p ∧ ¬(pairRegion (layout s).output).Contains p)
  exclusive p := (pairRegion (layout s).output).Contains p ∨ (stack s).Contains p

structure LocalInvocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  map : ∀ i : Image, (i.program base).CodeLoaded cpu.mem
  codesValid : ∀ i : Image, (imageRegion base i).Valid
  inputValid : (pairRegion (layout cpu).input).Valid
  outputValid : (pairRegion (layout cpu).output).Valid
  stackValid : (stack cpu).Valid
  poolValid : (constants base).Valid
  stackInput : (stack cpu).Disjoint (pairRegion (layout cpu).input)
  stackOutput : (stack cpu).Disjoint (pairRegion (layout cpu).output)
  stackCode : ∀ i : Image, (stack cpu).Disjoint (imageRegion base i)
  outputCode : ∀ i : Image, (pairRegion (layout cpu).output).Disjoint (imageRegion base i)
  stackPool : (stack cpu).Disjoint (constants base)
  outputPool : (pairRegion (layout cpu).output).Disjoint (constants base)
  shares : (layout cpu).output = (layout cpu).input ∨
    (pairRegion (layout cpu).output).Disjoint (pairRegion (layout cpu).input)
  readInput : ∀ p, (pairRegion (layout cpu).input).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (pairRegion (layout cpu).output).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  readPool : ∀ p, (constants base).Contains p → cpu.mem.canRead p 1 = true
  inputCanonical : (Crypto.BlsFp2Mul.coeffs cpu.mem (layout cpu).input).canonical
  modulus : readWords cpu.mem (constants base).base = modulusWords
  inverse : cpu.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  spAligned : cpu.spAligned = true
  saveAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  leafAligned : (layout cpu).leafSpill.base &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (layout cpu).input.toNat % 8 = 0
  outputAligned : (layout cpu).output.toNat % 8 = 0

/-- The local serial premises are reusable under a containing routine's borrow. -/
structure Invocation (base : Word) extends LocalInvocation base where
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

theorem scratch_region (s : Arm64.State) : temporaryRegion (layout s).scratch = slice (stack s) 32 192 := by
  have addr : s.sp - 288#64 = s.sp - 320#64 + 32#64 := by bv_omega
  simp only [layout, temporaryRegion, slice, stack, addr]

theorem spill_region (s : Arm64.State) : (layout s).leafSpill = slice (stack s) 0 32 := by
  simp [layout, slice, stack]

theorem frame_eq (s : Arm64.State) : (saveRegion s).base = s.sp - 96#64 := by
  change (s.sp - 320#64) + 224#64 = _
  bv_omega

theorem scratch_inside {base : Word} (c : LocalInvocation base) (p : Word) :
    (temporaryRegion (layout c.cpu).scratch).Contains p → (stack c.cpu).Contains p := by
  rw [scratch_region]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 320; decide) (by decide) p

theorem spill_inside {base : Word} (c : LocalInvocation base) (p : Word) :
    (layout c.cpu).leafSpill.Contains p → (stack c.cpu).Contains p := by
  rw [spill_region]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 320; decide) (by decide) p

theorem saved_inside {base : Word} (c : LocalInvocation base) (p : Word) :
    (saveRegion c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change _ ≤ 320; decide) (by decide) p

theorem save_valid {base : Word} (c : LocalInvocation base) : (saveRegion c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change _ ≤ 320; decide) (by decide)

theorem spill_valid {base : Word} (c : LocalInvocation base) : (layout c.cpu).leafSpill.Valid := by
  rw [spill_region]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 320; decide) (by decide)

theorem layout_valid {base : Word} (c : LocalInvocation base) : (layout c.cpu).Valid := by
  refine ⟨c.inputValid, c.outputValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scratch_region]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 320; decide) (by decide)
  · intro p ⟨hit, source⟩; exact c.stackInput p ⟨scratch_inside c p hit, source⟩
  · intro p ⟨hit, output⟩; exact c.stackOutput p ⟨scratch_inside c p hit, output⟩
  · intro p ⟨hit, source⟩; exact c.stackInput p ⟨spill_inside c p hit, source⟩
  · intro p ⟨hit, output⟩; exact c.stackOutput p ⟨spill_inside c p hit, output⟩
  · rw [scratch_region, spill_region]
    exact slices_disjoint (stack c.cpu) 0 32 32 192 c.stackValid (by decide)
      (by change _ ≤ 320; decide) (by decide) (by decide)

theorem frame_write {base : Word} (c : LocalInvocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← frame_eq]
  exact caller_region_write _ _ (save_valid c) (fun p inFrame => c.writeStack p (saved_inside c p inFrame)) _ _
    (by have := i.isLt; change _ ≤ 96; omega)

theorem captured_facts {base : Word} (c : LocalInvocation base) : Captured c.cpu (captured c.cpu) :=
  capture_effect c.cpu c.spAligned c.saveAligned (frame_write c)

end Crypto.BlsFp2Square.ARM64
