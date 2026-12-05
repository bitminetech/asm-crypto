import Proofs.BlsFp12Square.RISCVEntry
import Proofs.BlsFpMul.Words
import Proofs.BlsFp12Square.RISCVSchedule
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp12Square.RISCV64

open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp12Mul (whole isCanonical)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def text (s : CPU) (image : Image) : Region := ⟨image.addr s, byteLength image.bytes + 2⟩

def parameters (s : CPU) : BorrowScope where
  shared p := (∃ image : Image, (text s image).Contains p) ∨ (constants s).Contains p ∨
    ((whole (layout s).input).Contains p ∧
      ¬ (whole (layout s).result).Contains p)
  exclusive p := (whole (layout s).result).Contains p ∨ (stack s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  permissions : ScopedPermissions (parameters cpu) cpu.mem
  codeValid : ∀ r : Image, (text cpu r).Valid
  stackValid : (stack cpu).Valid
  poolValid : (constants cpu).Valid
  inputValid : (whole (layout cpu).input).Valid
  resultValid : (whole (layout cpu).result).Valid
  stackCode : ∀ r : Image, (stack cpu).Disjoint (text cpu r)
  stackInput : (stack cpu).Disjoint (whole (layout cpu).input)
  stackResult : (stack cpu).Disjoint (whole (layout cpu).result)
  stackPool : (stack cpu).Disjoint (constants cpu)
  resultCode : ∀ r : Image, (whole (layout cpu).result).Disjoint (text cpu r)
  resultPool : (whole (layout cpu).result).Disjoint (constants cpu)
  inputAlias : (layout cpu).result = (layout cpu).input ∨
    (whole (layout cpu).result).Disjoint (whole (layout cpu).input)
  canonicalInput : isCanonical cpu.mem (layout cpu).input
  grantsInput : ReadWindow (whole (layout cpu).input) cpu.mem
  grantsResult : WriteWindow (whole (layout cpu).result) cpu.mem
  grantsPool : ReadWindow (constants cpu) cpu.mem
  readStack : ReadWindow (stack cpu) cpu.mem
  writeStack : WriteWindow (stack cpu) cpu.mem
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  alignedInput : (layout cpu).input.toNat % 8 = 0
  alignedOutput : (layout cpu).result.toNat % 8 = 0
  modulus : readWords cpu.mem (constants cpu).base = modulusWords
  inverse : cpu.mem.read64 ((constants cpu).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem work_slice (s : CPU) : workArea (layout s) = slice (stack s) 1264 864 := by
  change (⟨s.reg 2 - 976#64, 864⟩ : Region) = ⟨s.reg 2 - 2240#64 + 1264#64, 864⟩
  apply congrArg (fun x => Region.mk x 864)
  bv_omega

theorem child_slice (s : CPU) : (layout s).child = slice (stack s) 0 1264 := by
  change (⟨s.reg 2 - 2240#64, 1264⟩ : Region) = ⟨s.reg 2 - 2240#64 + 0#64, 1264⟩
  rw [BitVec.add_zero]

theorem work_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (workArea (layout c.cpu)).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 1264+864 ≤ 2240; decide) (by decide) p

theorem child_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p := by
  rw [child_slice]
  exact slice_inside _ _ _ c.stackValid (by change 1264 ≤ 2240; decide) (by decide) p

theorem valid_layout {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.resultValid, c.inputValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 1264+864 ≤ 2240; decide) (by decide)
  · exact fun p h => c.stackInput p ⟨work_inside c p h.1, h.2⟩
  · exact fun p h => c.stackResult p ⟨work_inside c p h.1, h.2⟩
  · rw [child_slice, work_slice]
    exact slices_disjoint _ 0 1264 1264 864 c.stackValid
      (by decide) (by change 1264+864 ≤ 2240; decide) (by decide) (by decide)
  · exact fun p h => c.stackInput p ⟨child_inside c p h.1, h.2⟩
  · exact fun p h => c.stackResult p ⟨child_inside c p h.1, h.2⟩

theorem code_held {base : Addr} (c : Invocation base) : HoldsImage c.cpu (parameters c.cpu) := by
  constructor
  intro i j fits
  exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ fits⟩)

end Crypto.BlsFp12Square.RISCV64
