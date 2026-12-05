import Proofs.BlsFp12MulLine.RISCVEntry
import Proofs.BlsFpMul.Words
import Proofs.BlsFp12MulLine.RISCVSchedule
import Proofs.BlsFp12MulLine.Values

namespace Crypto.BlsFp12MulLine.RISCV64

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
    ((layout s).lineRegion.Contains p)
  exclusive p := (layout s).stateRegion.Contains p ∨ (stack s).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  permissions : ScopedPermissions (parameters cpu) cpu.mem
  codeValid : ∀ r : Image, (text cpu r).Valid
  stackValid : (stack cpu).Valid
  poolValid : (constants cpu).Valid
  lineValid : ((layout cpu).lineRegion).Valid
  stateValid : ((layout cpu).stateRegion).Valid
  stackCode : ∀ r : Image, (stack cpu).Disjoint (text cpu r)
  stackLine : (stack cpu).Disjoint ((layout cpu).lineRegion)
  stackState : (stack cpu).Disjoint ((layout cpu).stateRegion)
  stackPool : (stack cpu).Disjoint (constants cpu)
  stateCode : ∀ r : Image, ((layout cpu).stateRegion).Disjoint (text cpu r)
  statePool : ((layout cpu).stateRegion).Disjoint (constants cpu)
  stateLine : (layout cpu).stateRegion.Disjoint (layout cpu).lineRegion
  stateCanonical : ∀ i : Fin 6,
    (readFp2 cpu.mem ((Operand.writable (.accumulator i)).address (layout cpu))).canonical
  lineCanonical : ∀ i : Fin 3, (readFp2 cpu.mem ((Operand.line i).address (layout cpu))).canonical
  readState : ReadWindow (layout cpu).stateRegion cpu.mem
  grantsLine : ReadWindow ((layout cpu).lineRegion) cpu.mem
  writeState : WriteWindow ((layout cpu).stateRegion) cpu.mem
  grantsPool : ReadWindow (constants cpu) cpu.mem
  readStack : ReadWindow (stack cpu) cpu.mem
  writeStack : WriteWindow (stack cpu) cpu.mem
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  alignedLine : (layout cpu).line.toNat % 8 = 0
  alignedState : (layout cpu).accumulator.toNat % 8 = 0
  modulus : readWords cpu.mem (constants cpu).base = modulusWords
  inverse : cpu.mem.read64 ((constants cpu).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem work_slice (s : CPU) : (layout s).workRegion = slice (stack s) 384 1344 := by
  change (⟨s.reg 2 - 1456#64, 1344⟩ : Region) = ⟨s.reg 2 - 1840#64 + 384#64, 1344⟩
  apply congrArg (fun x => Region.mk x 1344)
  bv_omega

theorem child_slice (s : CPU) : (layout s).child = slice (stack s) 0 384 := by
  change (⟨s.reg 2 - 1840#64, 384⟩ : Region) = ⟨s.reg 2 - 1840#64 + 0#64, 384⟩
  rw [BitVec.add_zero]

theorem work_inside {base : Addr} (c : Invocation base) (p : Addr) :
    ((layout c.cpu).workRegion).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 384+1344 ≤ 1840; decide) (by decide) p

theorem child_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p := by
  rw [child_slice]
  exact slice_inside _ _ _ c.stackValid (by change 384 ≤ 1840; decide) (by decide) p

theorem valid_layout {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.stateValid, c.lineValid, ?_, c.stateLine, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 384+1344 ≤ 1840; decide) (by decide)
  · exact fun p h => c.stackState p ⟨work_inside c p h.2, h.1⟩
  · exact fun p h => c.stackLine p ⟨work_inside c p h.2, h.1⟩
  · exact fun p h => c.stackState p ⟨child_inside c p h.1, h.2⟩
  · exact fun p h => c.stackLine p ⟨child_inside c p h.1, h.2⟩
  · rw [child_slice, work_slice]
    exact slices_disjoint _ 0 384 384 1344 c.stackValid
      (by decide) (by change 384+1344 ≤ 1840; decide) (by decide) (by decide)

theorem code_held {base : Addr} (c : Invocation base) : HoldsImage c.cpu (parameters c.cpu) := by
  constructor
  intro i j fits
  exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ fits⟩)

end Crypto.BlsFp12MulLine.RISCV64
