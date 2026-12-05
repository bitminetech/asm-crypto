import Proofs.BlsFp12MulLine.ARMDispatch
import Proofs.BlsFp6Mul.ARMAddSub
import Proofs.BlsFp6Mul.ARMWordValue

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Mul.ARM64 (BinaryAccess packed_words words_injective)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFp2Add.ARM64 (offset high_outside)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

private theorem lane_offset (high : Bool) : offset high = BitVec.ofNat 64 (if high then 48 else 0) := by
  cases high <;> rfl

private theorem laneFits (high : Bool) (i : Fin 6) :
    (if high then 48 else 0) + i.val * 8 + 8 ≤ 96 := by
  have bound := i.isLt
  cases high <;> simp <;> omega

theorem binary_access {base : Word} (c : Invocation base) {s : Arm64.State}
    (d : Destination) (a b : Operand) (ctx : Context base c.cpu s)
    (x : s.readReg64 .x1 = a.address (layout c.cpu)) (y : s.readReg64 .x2 = b.address (layout c.cpu))
    (z : s.readReg64 .x0 = d.address (layout c.cpu))
    (canA : (readFp2 s.mem (a.address (layout c.cpu))).canonical) (canB : (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    BinaryAccess s (constants base).base := by
  have valid := layout_valid c
  let out := d.address (layout c.cpu)
  have dest := (Operand.writable d).valid valid
  have short : (Region.mk out 48).Valid := by
    change out.toNat + 96 ≤ 2^64 at dest
    change out.toNat + 48 ≤ 2^64
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro high lane
    rw [x, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ (a.valid valid) (read_pair c ctx a) _ _ (laneFits high lane)
  · intro high lane
    rw [y, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ (b.valid valid) (read_pair c ctx b) _ _ (laneFits high lane)
  · intro high lane
    rw [z, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ (dest) (operation_write c ctx (.fp2 d (.add a b))) _ _ (laneFits high lane)
  · intro lane
    exact caller_region_read _ _ c.constantsValid (fun p h => ctx.readable p 1 (c.readConstants p h)) _ _
      (by change _ ≤ 56; have := lane.isLt; omega)
  · apply words_injective
    rw [← packed_words, ctx.modulus, Crypto.BlsFpNeg.modulusWords_value]
  · rw [x]; exact canA
  · rw [y]; exact canB
  · rw [x,z]; exact high_outside _ _ dest (a.valid valid) (pair_alias c d a)
  · rw [y,z]; exact high_outside _ _ dest (b.valid valid) (pair_alias c d b)
  · intro lane
    rw [z]
    apply caller_outside_delta _ short
    intro collision
    have inc := caller_region_contains_offset _ c.constantsValid lane.val (by change _ < 56; have := lane.isLt; omega)
    apply output_constants c (.fp2 d (.add a b)) _ ⟨?_, inc⟩
    change _ ∧ _ < out.toNat + 48 at collision
    change _ ∧ _ < out.toNat + 96
    exact ⟨collision.1, by have := collision.2; omega⟩

theorem add_pool {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64Add2Delta) (high : Bool) :
    BlsFp2Add.ARM64.constantAddr high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Add.ARM64.phaseStart high)} =
      (constants base).base := by
  cases high <;> simp only [BlsFp2Add.ARM64.constantAddr, pc, constants, BlsFp2Mul.ARM64.constants,
    BlsFp2Mul.ARM64.wordRegion, BitVec.add_assoc] <;> rfl

theorem subtract_pool {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64Sub2Delta) (high : Bool) :
    BlsFp2Sub.ARM64.constantAddr high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Sub.ARM64.phaseStart high)} =
      (constants base).base := by
  cases high <;> simp only [BlsFp2Sub.ARM64.constantAddr, pc, constants, BlsFp2Mul.ARM64.constants,
    BlsFp2Mul.ARM64.wordRegion, BitVec.add_assoc] <;> rfl

private theorem binary_left {s : Arm64.State} {p : Word} (b : BinaryAccess s p) (high : Bool) :
    (readWords s.mem (s.readReg64 .x1 + offset high)).value < BlsFpNeg.modulus := by
  cases high
  · simpa only [show offset false = 0#64 from rfl, BitVec.add_zero] using b.leftCanonical.1
  · exact b.leftCanonical.2

private theorem binary_right {s : Arm64.State} {p : Word} (b : BinaryAccess s p) (high : Bool) :
    (readWords s.mem (s.readReg64 .x2 + offset high)).value < BlsFpNeg.modulus := by
  cases high
  · simpa only [show offset false = 0#64 from rfl, BitVec.add_zero] using b.rightCanonical.1
  · exact b.rightCanonical.2

theorem addition_operands {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64Add2Delta) (b : BinaryAccess s (constants base).base)
    (high : Bool) :
    BlsFp2Add.ARM64.Operands high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Add.ARM64.phaseStart high)} :=
  ⟨b.readLeft high, b.readRight high, (add_pool pc high).symm ▸ b.readPool, (add_pool pc high).symm ▸ b.poolValue,
    b.writeDst high, binary_left b high, binary_right b high⟩

theorem subtraction_operands {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64Sub2Delta) (b : BinaryAccess s (constants base).base)
    (high : Bool) :
    BlsFp2Sub.ARM64.Operands high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Sub.ARM64.phaseStart high)} :=
  ⟨b.readLeft high, b.readRight high, (subtract_pool pc high).symm ▸ b.readPool,
    (subtract_pool pc high).symm ▸ b.poolValue, b.writeDst high, binary_left b high, binary_right b high⟩

end Crypto.BlsFp12MulLine.ARM64
