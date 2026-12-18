import Proofs.BlsG2MulNegX.RISCVContext
import Proofs.BlsG2MulNegX.RISCVChildren

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.Baseline (Region)
variable {base : Addr} {c : Invocation base} {s t : CPU}

open Crypto.BlsG2Mul.Standard.RISCV64 (addAnchor)

structure MulEntry (c : Invocation base) (s : CPU) extends Current c s where
  pc : s.pc = mulBase c.cpu.pc
  link : s.reg 1 = c.cpu.pc + 44#64
  sp : s.reg 2 = (frame c.cpu).base
  src : s.reg 10 = point c.cpu
  key : s.reg 11 = parameter c.cpu
  dst : s.reg 12 = pos c.cpu

theorem MulEntry.extent_eq (h : MulEntry c s) (r : BlsG2Mul.Standard.RISCV64.FullImage) :
    BlsG2Mul.Standard.RISCV64.extent s r = extent c.cpu (.mul r) := by
  unfold BlsG2Mul.Standard.RISCV64.extent
  rw [mul_image_addr (b := mulAnchor c.cpu) h.pc r]
  rfl

theorem MulEntry.placement (h : MulEntry c s) :
    BlsG2Mul.Standard.RISCV64.Placed s s := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro r
    rw [mul_image_addr (b := mulAnchor c.cpu) h.pc r]
    exact h.placed.loaded.bytes (.mul r)
  · intro r i hi
    rw [mul_image_addr (b := mulAnchor c.cpu) h.pc r]
    exact h.placed.loaded.readOnly (.mul r) i hi
  · intro r
    rw [h.extent_eq]
    exact h.placed.exec (.mul r)
  · intro r
    rw [h.extent_eq]
    exact h.placed.even (.mul r)

theorem MulEntry.stack (h : MulEntry c s) :
    BlsG2Mul.Standard.RISCV64.stackRegion s = slice (stackRegion c.cpu) 0 2752 := by
  unfold BlsG2Mul.Standard.RISCV64.stackRegion
  rw [h.sp]
  unfold stackRegion frame slice
  congr 1
  bv_omega

theorem MulEntry.pool_eq (h : MulEntry c s) :
    BlsG2Mul.Standard.RISCV64.poolRegion s = poolRegion c.cpu ∧
    BlsG2Mul.Standard.RISCV64.arithmeticPool s = arithmeticPool c.cpu ∧
    BlsG2Mul.Standard.RISCV64.oneRegion s = oneRegion c.cpu ∧
    BlsG2Mul.Standard.RISCV64.infinityRegion s = infinityRegion c.cpu := by
  have eq : s.pc = (mulAnchor c.cpu).pc := h.pc
  refine ⟨?_,?_,?_,?_⟩
  · change BlsG2Add.RISCV64.poolRegion (addAnchor s) = BlsG2Add.RISCV64.poolRegion (addAnchor (mulAnchor c.cpu))
    simp only [BlsG2Add.RISCV64.poolRegion,BlsG2Add.RISCV64.constants,BlsG2Add.RISCV64.doubleAnchor,
      BlsG2Double.RISCV64.constants,BlsG2Double.RISCV64.arithmeticPool,
      BlsG2Double.RISCV64.anchor,BlsFp2MulStandard.RISCV64.constants,addAnchor,eq]
  · funext op
    change BlsG2Add.RISCV64.arithmeticPool (addAnchor s) op =
      BlsG2Add.RISCV64.arithmeticPool (addAnchor (mulAnchor c.cpu)) op
    simp only [BlsG2Add.RISCV64.arithmeticPool,BlsG2Add.RISCV64.doubleAnchor,
      BlsG2Double.RISCV64.arithmeticPool,BlsG2Double.RISCV64.anchor,
      BlsFp2MulStandard.RISCV64.constants,addAnchor,eq]
  · simp only [oneRegion,BlsG2Mul.Standard.RISCV64.oneRegion,BlsG2Add.RISCV64.oneRegion,addAnchor,eq]
  · simp only [infinityRegion,BlsG2Mul.Standard.RISCV64.infinityRegion,eq]

#print axioms MulEntry.placement
#print axioms MulEntry.pool_eq
end Crypto.BlsG2MulNegX.RISCV64
