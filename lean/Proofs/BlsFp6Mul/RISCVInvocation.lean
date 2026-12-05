import Proofs.BlsFp6Mul.RISCVEntry
import Proofs.BlsFpMul.Words
import Proofs.BlsFp6Mul.RISCVSchedule
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp6Mul.RISCV64

open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp6Neg (fullRegion fp2Region readFp6)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def text (s : CPU) (image : Image) : Region := ⟨image.addr s, byteLength image.bytes + 2⟩

def parameters (s : CPU) : BorrowScope where
  shared p := (∃ image : Image, (text s image).Contains p) ∨ (constants s).Contains p ∨
    (((fullRegion (layout s).left).Contains p ∨ (fullRegion (layout s).right).Contains p) ∧
      ¬ (fullRegion (layout s).result).Contains p)
  exclusive p := (fullRegion (layout s).result).Contains p ∨ (stack s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  permissions : ScopedPermissions (parameters cpu) cpu.mem
  codeValid : ∀ r : Image, (text cpu r).Valid
  stackValid : (stack cpu).Valid
  poolValid : (constants cpu).Valid
  leftValid : (fullRegion (layout cpu).left).Valid
  rightValid : (fullRegion (layout cpu).right).Valid
  resultValid : (fullRegion (layout cpu).result).Valid
  stackCode : ∀ r : Image, (stack cpu).Disjoint (text cpu r)
  stackLeft : (stack cpu).Disjoint (fullRegion (layout cpu).left)
  stackRight : (stack cpu).Disjoint (fullRegion (layout cpu).right)
  stackResult : (stack cpu).Disjoint (fullRegion (layout cpu).result)
  stackPool : (stack cpu).Disjoint (constants cpu)
  resultCode : ∀ r : Image, (fullRegion (layout cpu).result).Disjoint (text cpu r)
  resultPool : (fullRegion (layout cpu).result).Disjoint (constants cpu)
  aliasLeft : (layout cpu).result = (layout cpu).left ∨
    (fullRegion (layout cpu).result).Disjoint (fullRegion (layout cpu).left)
  aliasRight : (layout cpu).result = (layout cpu).right ∨
    (fullRegion (layout cpu).result).Disjoint (fullRegion (layout cpu).right)
  canonicalLeft : canonical (readFp6 cpu.mem (layout cpu).left).bytes
  canonicalRight : canonical (readFp6 cpu.mem (layout cpu).right).bytes
  grantsLeft : ReadWindow (fullRegion (layout cpu).left) cpu.mem
  grantsRight : ReadWindow (fullRegion (layout cpu).right) cpu.mem
  grantsResult : WriteWindow (fullRegion (layout cpu).result) cpu.mem
  grantsPool : ReadWindow (constants cpu) cpu.mem
  readStack : ReadWindow (stack cpu) cpu.mem
  writeStack : WriteWindow (stack cpu) cpu.mem
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  alignedLeft : (layout cpu).left.toNat % 8 = 0
  alignedRight : (layout cpu).right.toNat % 8 = 0
  alignedOutput : (layout cpu).result.toNat % 8 = 0
  modulus : readWords cpu.mem (constants cpu).base = modulusWords
  inverse : cpu.mem.read64 ((constants cpu).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem work_slice (s : CPU) : workRegion (layout s) = slice (stack s) 384 768 := by
  change (⟨s.reg 2 - 880#64, 768⟩ : Region) = ⟨s.reg 2 - 1264#64 + 384#64, 768⟩
  congr 1
  bv_omega

theorem child_slice (s : CPU) : (layout s).child = slice (stack s) 0 384 := by
  change (⟨s.reg 2 - 1264#64, 384⟩ : Region) = ⟨s.reg 2 - 1264#64 + 0#64, 384⟩
  rw [BitVec.add_zero]

theorem work_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (workRegion (layout c.cpu)).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 384+768 ≤ 1264; decide) (by decide) p

theorem child_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p := by
  rw [child_slice]
  exact slice_inside _ _ _ c.stackValid (by change 384 ≤ 1264; decide) (by decide) p

theorem valid_layout {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.resultValid, c.leftValid, c.rightValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 384+768 ≤ 1264; decide) (by decide)
  · exact fun p h => c.stackLeft p ⟨work_inside c p h.1, h.2⟩
  · exact fun p h => c.stackRight p ⟨work_inside c p h.1, h.2⟩
  · exact fun p h => c.stackResult p ⟨work_inside c p h.1, h.2⟩
  · rw [child_slice, work_slice]
    exact slices_disjoint _ 0 384 384 768 c.stackValid
      (by decide) (by change 384+768 ≤ 1264; decide) (by decide) (by decide)
  · exact fun p h => c.stackLeft p ⟨child_inside c p h.1, h.2⟩
  · exact fun p h => c.stackRight p ⟨child_inside c p h.1, h.2⟩

theorem code_held {base : Addr} (c : Invocation base) : HoldsImage c.cpu (parameters c.cpu) := by
  constructor
  intro i j fits
  exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ fits⟩)

end Crypto.BlsFp6Mul.RISCV64
