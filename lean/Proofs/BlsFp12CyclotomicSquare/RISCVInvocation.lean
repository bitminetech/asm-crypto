import Proofs.BlsFp12CyclotomicSquare.RISCVEntry
import Proofs.BlsFpMul.Words
import Proofs.BlsFp12CyclotomicSquare.RISCVSchedule
import Proofs.BlsFp12MulLine.Values

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp6Neg (readFp2)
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
    ((layout s).inPlace = false ∧ (layout s).inputRegion.Contains p)
  exclusive p := (layout s).resultRegion.Contains p ∨ (stack s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  permissions : ScopedPermissions (parameters cpu) cpu.mem
  codeValid : ∀ r : Image, (text cpu r).Valid
  stackValid : (stack cpu).Valid
  poolValid : (constants cpu).Valid
  inputValid : ((layout cpu).inputRegion).Valid
  resultValid : ((layout cpu).resultRegion).Valid
  stackCode : ∀ r : Image, (stack cpu).Disjoint (text cpu r)
  stackInput : (stack cpu).Disjoint ((layout cpu).inputRegion)
  stackResult : (stack cpu).Disjoint ((layout cpu).resultRegion)
  stackPool : (stack cpu).Disjoint (constants cpu)
  resultCode : ∀ r : Image, ((layout cpu).resultRegion).Disjoint (text cpu r)
  resultPool : ((layout cpu).resultRegion).Disjoint (constants cpu)
  compatible : (layout cpu).result = (layout cpu).input ∨
    (layout cpu).resultRegion.Disjoint (layout cpu).inputRegion
  inputCanonical : ∀ i : Fin 6,
    (readFp2 cpu.mem ((Operand.input i).address (layout cpu))).canonical
  readResult : ReadWindow (layout cpu).resultRegion cpu.mem
  readInput : ReadWindow ((layout cpu).inputRegion) cpu.mem
  writeResult : WriteWindow ((layout cpu).resultRegion) cpu.mem
  grantsPool : ReadWindow (constants cpu) cpu.mem
  readStack : ReadWindow (stack cpu) cpu.mem
  writeStack : WriteWindow (stack cpu) cpu.mem
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  inputAligned : (layout cpu).input.toNat % 8 = 0
  resultAligned : (layout cpu).result.toNat % 8 = 0
  modulus : readWords cpu.mem (constants cpu).base = modulusWords
  inverse : cpu.mem.read64 ((constants cpu).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem work_slice (s : CPU) : (layout s).workRegion = slice (stack s) 384 768 := by
  change (⟨s.reg 2 - 880#64, 768⟩ : Region) = ⟨s.reg 2 - 1264#64 + 384#64, 768⟩
  apply congrArg (fun x => Region.mk x 768)
  bv_omega

theorem child_slice (s : CPU) : (layout s).child = slice (stack s) 0 384 := by
  change (⟨s.reg 2 - 1264#64, 384⟩ : Region) = ⟨s.reg 2 - 1264#64 + 0#64, 384⟩
  rw [BitVec.add_zero]

theorem work_inside {base : Addr} (c : Invocation base) (p : Addr) :
    ((layout c.cpu).workRegion).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 384+768 ≤ 1264; decide) (by decide) p

theorem child_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p := by
  rw [child_slice]
  exact slice_inside _ _ _ c.stackValid (by change 384 ≤ 1264; decide) (by decide) p

theorem valid_layout {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.resultValid, c.inputValid, ?_, c.compatible, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 384+768 ≤ 1264; decide) (by decide)
  · exact fun p h => c.stackResult p ⟨work_inside c p h.1, h.2⟩
  · exact fun p h => c.stackInput p ⟨work_inside c p h.1, h.2⟩
  · exact fun p h => c.stackResult p ⟨child_inside c p h.1, h.2⟩
  · exact fun p h => c.stackInput p ⟨child_inside c p h.1, h.2⟩
  · rw [child_slice, work_slice]
    exact slices_disjoint _ 0 384 384 768 c.stackValid
      (by decide) (by change 384+768 ≤ 1264; decide) (by decide) (by decide)

theorem code_held {base : Addr} (c : Invocation base) : HoldsImage c.cpu (parameters c.cpu) := by
  constructor
  intro i j fits
  exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ fits⟩)

end Crypto.BlsFp12CyclotomicSquare.RISCV64
