import Proofs.BlsFp2MulFp.ARMEntry

namespace Crypto.BlsFp2MulFp.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp2Mul (fieldRegion pairRegion fieldValue)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def stack (s : Arm64.State) : Region := ⟨s.sp - 128#64, 128⟩
def saveRegion (s : Arm64.State) : Region := slice (stack s) 32 96

def imageRegion (base : Word) (i : Image) : Region :=
  match i with
  | .wrapper => ⟨base, 100⟩
  | .multiply => Crypto.BlsFpMul.ARM64.imageRegion (base + BitVec.ofInt 64 arm64MulDelta)

def constants (base : Word) : Region :=
  Crypto.BlsFpMul.ARM64.modulusRegion (base + BitVec.ofInt 64 arm64MulDelta)

def scopeAt (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (∃ image : Image, (imageRegion base image).Contains p) ∨ (constants base).Contains p ∨
    (((pairRegion (layout s).input).Contains p ∨ (fieldRegion (layout s).scalar).Contains p) ∧
      ¬(pairRegion (layout s).output).Contains p)
  exclusive p := (pairRegion (layout s).output).Contains p ∨ (stack s).Contains p

structure Invocation (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  map : ∀ i : Image, (i.program base).CodeLoaded cpu.mem
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem
  codesValid : ∀ i : Image, (imageRegion base i).Valid
  inputValid : (pairRegion (layout cpu).input).Valid
  scalarValid : (fieldRegion (layout cpu).scalar).Valid
  outputValid : (pairRegion (layout cpu).output).Valid
  stackValid : (stack cpu).Valid
  poolValid : (constants base).Valid
  stackInput : (stack cpu).Disjoint (pairRegion (layout cpu).input)
  stackScalar : (stack cpu).Disjoint (fieldRegion (layout cpu).scalar)
  stackOutput : (stack cpu).Disjoint (pairRegion (layout cpu).output)
  stackCode : ∀ i : Image, (stack cpu).Disjoint (imageRegion base i)
  outputCode : ∀ i : Image, (pairRegion (layout cpu).output).Disjoint (imageRegion base i)
  stackPool : (stack cpu).Disjoint (constants base)
  outputPool : (pairRegion (layout cpu).output).Disjoint (constants base)
  shares : (layout cpu).output = (layout cpu).input ∨
    (pairRegion (layout cpu).output).Disjoint (pairRegion (layout cpu).input)
  outputScalar : (pairRegion (layout cpu).output).Disjoint (fieldRegion (layout cpu).scalar)
  readScalar : ∀ p, (fieldRegion (layout cpu).scalar).Contains p → cpu.mem.canRead p 1 = true
  readInput : ∀ p, (pairRegion (layout cpu).input).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (pairRegion (layout cpu).output).Contains p → cpu.mem.canWrite p 1 = true
  readStack : ∀ p, (stack cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stack cpu).Contains p → cpu.mem.canWrite p 1 = true
  readPool : ∀ p, (constants base).Contains p → cpu.mem.canRead p 1 = true
  inputCanonical : (Crypto.BlsFp2Mul.coeffs cpu.mem (layout cpu).input).canonical
  scalarCanonical : fieldValue cpu.mem (layout cpu).scalar < BlsFpNeg.modulus
  modulus : readWords cpu.mem (constants base).base = modulusWords
  inverse : cpu.mem.read64 ((constants base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  spAligned : cpu.spAligned = true
  saveAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  leafAligned : (layout cpu).spill.base &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (layout cpu).input.toNat % 8 = 0
  scalarAligned : (layout cpu).scalar.toNat % 8 = 0
  outputAligned : (layout cpu).output.toNat % 8 = 0

theorem spill_region (s : Arm64.State) : (layout s).spill = slice (stack s) 0 32 := by
  simp [layout, slice, stack]

theorem frame_eq (s : Arm64.State) : (saveRegion s).base = s.sp - 96#64 := by
  change (s.sp - 128#64) + 32#64 = _
  bv_omega

theorem spill_inside {base : Word} (c : Invocation base) (p : Word) :
    (layout c.cpu).spill.Contains p → (stack c.cpu).Contains p := by
  rw [spill_region]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 128; decide) (by decide) p

theorem saved_inside {base : Word} (c : Invocation base) (p : Word) :
    (saveRegion c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change _ ≤ 128; decide) (by decide) p

theorem save_valid {base : Word} (c : Invocation base) : (saveRegion c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change _ ≤ 128; decide) (by decide)

theorem spill_valid {base : Word} (c : Invocation base) : (layout c.cpu).spill.Valid := by
  rw [spill_region]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 128; decide) (by decide)

theorem layout_valid {base : Word} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.outputValid, c.inputValid, c.scalarValid, c.shares, c.outputScalar, ?_, ?_, ?_⟩
  · intro p ⟨hit, source⟩; exact c.stackOutput p ⟨spill_inside c p hit, source⟩
  · intro p ⟨hit, source⟩; exact c.stackInput p ⟨spill_inside c p hit, source⟩
  · intro p ⟨hit, source⟩; exact c.stackScalar p ⟨spill_inside c p hit, source⟩

theorem frame_write {base : Word} (c : Invocation base) (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← frame_eq]
  exact caller_region_write _ _ (save_valid c) (fun p inFrame => c.writeStack p (saved_inside c p inFrame)) _ _
    (by have := i.isLt; change _ ≤ 96; omega)

theorem captured_facts {base : Word} (c : Invocation base) : Captured c.cpu (captured c.cpu) :=
  capture_effect c.cpu c.spAligned c.saveAligned (frame_write c)

end Crypto.BlsFp2MulFp.ARM64
