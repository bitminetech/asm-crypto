import Proofs.BlsG2Add.ARMWindows
import Proofs.BlsFp6Mul.ARMAddSub

set_option autoImplicit false

namespace Crypto.BlsG2Add.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Add.ARM64 (offset high_outside)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.ARM64 (BinaryAccess keepPlatform storePair pair_stored pair_outside)
open Crypto.BlsG2Double (residue)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

private theorem lane_offset (high : Bool) : offset high = BitVec.ofNat 64 (if high then 48 else 0) := by
  cases high <;> rfl

private theorem laneFits (high : Bool) (i : Fin 6) :
    (if high then 48 else 0) + i.val * 8 + 8 ≤ 96 := by
  have bound := i.isLt
  cases high <;> simp <;> omega

theorem binary_access {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (ctx : Context base c.cpu s)
    (x : s.readReg64 .x1 = (operandRegion (layout c.cpu) a).base) (y : s.readReg64 .x2 = (operandRegion (layout c.cpu) b).base)
    (z : s.readReg64 .x0 = (workSlot (layout c.cpu) i).base)
    (canA : reduced (operandValue (layout c.cpu) s.mem a)) (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    BinaryAccess s (constantPool base).base := by
  have valid := layout_valid c
  let out := (workSlot (layout c.cpu) i).base
  have d := workSlot_valid valid i
  have short : (Region.mk out 48).Valid := by
    change out.toNat + 96 ≤ 2^64 at d
    change out.toNat + 48 ≤ 2^64
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro high lane
    rw [x, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ (operand_valid c a) (area_read c ctx a) _ _ (by rw [operand_width]; exact laneFits high lane)
  · intro high lane
    rw [y, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ (operand_valid c b) (area_read c ctx b) _ _ (by rw [operand_width]; exact laneFits high lane)
  · intro high lane
    rw [z, lane_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ (workSlot_valid valid i) (area_write c ctx i) _ _ (laneFits high lane)
  · intro lane
    exact caller_region_read _ _ c.poolValid (fun p h => ctx.readable p 1 (c.readPool p h)) _ _
      (by change _ ≤ 56; have := lane.isLt; omega)
  · exact ctx.modulus
  · rw [x]; exact canA
  · rw [y]; exact canB
  · rw [x, z]
    have eq : BlsFp2Add.ARM64.fieldRegion (operandRegion (layout c.cpu) a).base = operandRegion (layout c.cpu) a :=
      by cases a <;> rfl
    exact high_outside _ _ d (eq.symm ▸ operand_valid c a) (by rw [eq]; exact area_alias c i a)
  · rw [y, z]
    have eq : BlsFp2Add.ARM64.fieldRegion (operandRegion (layout c.cpu) b).base = operandRegion (layout c.cpu) b :=
      by cases b <;> rfl
    exact high_outside _ _ d (eq.symm ▸ operand_valid c b) (by rw [eq]; exact area_alias c i b)
  · intro lane
    rw [z]
    apply caller_outside_delta _ short
    intro collision
    have inc := caller_region_contains_offset _ c.poolValid lane.val (by change _ < 56; have := lane.isLt; omega)
    apply result_constants c i _ ⟨?_, inc⟩
    change _ ∧ _ < out.toNat + 48 at collision
    change _ ∧ _ < out.toNat + 96
    exact ⟨collision.1, by have := collision.2; omega⟩

theorem add_pool {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64AddDelta) (high : Bool) :
    BlsFp2Add.ARM64.constantAddr high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Add.ARM64.phaseStart high)} =
      (constantPool base).base := by
  cases high <;> simp only [BlsFp2Add.ARM64.constantAddr, pc, constantPool, BlsG2Double.ARM64.constantPool, doubleBase, BlsFp2Mul.ARM64.constants,
    BlsFp2Mul.ARM64.wordRegion, BitVec.add_assoc] <;> rfl

theorem subtract_pool {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64SubDelta) (high : Bool) :
    BlsFp2Sub.ARM64.constantAddr high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Sub.ARM64.phaseStart high)} =
      (constantPool base).base := by
  cases high <;> simp only [BlsFp2Sub.ARM64.constantAddr, pc, constantPool, BlsG2Double.ARM64.constantPool, doubleBase, BlsFp2Mul.ARM64.constants,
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
    (pc : s.pc = base + BitVec.ofInt 64 arm64AddDelta) (b : BinaryAccess s (constantPool base).base)
    (high : Bool) :
    BlsFp2Add.ARM64.Operands high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Add.ARM64.phaseStart high)} :=
  ⟨b.readLeft high, b.readRight high, (add_pool pc high).symm ▸ b.readPool, (add_pool pc high).symm ▸ b.poolValue,
    b.writeDst high, binary_left b high, binary_right b high⟩

theorem subtraction_operands {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofInt 64 arm64SubDelta) (b : BinaryAccess s (constantPool base).base)
    (high : Bool) :
    BlsFp2Sub.ARM64.Operands high {s with pc := s.pc + BitVec.ofNat 64 (BlsFp2Sub.ARM64.phaseStart high)} :=
  ⟨b.readLeft high, b.readRight high, (subtract_pool pc high).symm ▸ b.readPool,
    (subtract_pool pc high).symm ▸ b.poolValue, b.writeDst high, binary_left b high, binary_right b high⟩

attribute [local irreducible] runDecoded

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem addition_execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.add, i, a, b⟩ s)
    (canA : reduced (operandValue (layout c.cpu) s.mem a)) (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    let out := BlsFp2Add.ARM64.execute s
    ∃ events, LinkedExecution base s events out ∧
      StageEffect (layout c.cpu) ⟨.add, i, a, b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧
      RegisterFrame keepPlatform s out ∧
      Replay ((Image.ofCallee .add).program base) s BlsFp2Add.ARM64.code events out := by
  have permissions := binary_access c i a b ctx go.left (go.right (by simp [Stage.callee])) go.output canA canB
  have lower := addition_operands go.pc permissions false
  have upper := addition_operands go.pc permissions true
  have pcZero : s.pc + BitVec.ofNat 64 (BlsFp2Add.ARM64.phaseStart false) = s.pc :=
    BitVec.add_zero s.pc
  rw [pcZero] at lower
  have pool : BlsFp2Add.ARM64.constantAddr false s = (constantPool base).base := by
    have p := add_pool go.pc false
    rw [pcZero] at p
    exact p
  have upperUse : BlsFp2Add.ARM64.SecondCoefficient s :=
    ⟨upper, permissions.earlierLeft, permissions.earlierRight,
      fun j => by rw [pool]; exact permissions.earlierPool j⟩
  obtain ⟨written, ret, sp, status⟩ := BlsFp2Add.ARM64.serial s go.running lower upperUse
  let answer := BlsFp2Add.addCoefficients
    (readFp2 s.mem (s.readReg64 .x1)) (readFp2 s.mem (s.readReg64 .x2))
  have mem : (BlsFp2Add.ARM64.execute s).mem = storePair s.mem (s.readReg64 .x0) answer := written
  have exactCode : checkStraightLine (routineImage BlsFp2Add.arm64Instructions) 0 BlsFp2Add.ARM64.code = true := by
    decide +kernel
  have atEntry : s.pc = ((Image.ofCallee .add).program base).base + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]
    exact go.pc.trans (callee_location base .add).symm
  obtain ⟨events, replay⟩ := fragment_replay exactCode atEntry (placed (Image.ofCallee .add)) (status.trans go.running)
  have trace : Replay ((Image.ofCallee .add).program base) s BlsFp2Add.ARM64.code events (BlsFp2Add.ARM64.execute s) := replay
  have dst : s.readReg64 .x0 = (workSlot (layout c.cpu) i).base := go.output
  have step : StageEffect (layout c.cpu) ⟨.add, i, a, b⟩ s.mem (BlsFp2Add.ARM64.execute s).mem := by
    have destValid := workSlot_valid (layout_valid c) i
    constructor
    · change (readFp2 (BlsFp2Add.ARM64.execute s).mem ((workSlot (layout c.cpu) i).base)).values = _
      rw [mem, dst]
      exact (congrArg BlsFp2Add.Coefficients.values
        (pair_stored s.mem ((workSlot (layout c.cpu) i).base) answer destValid)).trans (by
        have numeric := BlsFp2Add.coefficients_reference _ _ permissions.leftCanonical permissions.rightCanonical
        change answer.values = _ at numeric
        unfold BlsFp2Add.reference BlsFpAdd.reference at numeric
        simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
        simpa only [residue, operandValue, go.left, go.right (by simp [Stage.callee]), BlsFp6Mul.add, Crypto.BlsFp2Mul.subtract,
        Crypto.BlsFp2Add.Coefficients.values] using numeric)
    · intro p _ outside
      rw [mem, dst]
      exact pair_outside _ _ _ destValid p outside
  have regs : RegisterFrame keepPlatform s (BlsFp2Add.ARM64.execute s) :=
    decoded_register_frame _ _ _ (by decide +kernel)
  exact ⟨events, replay_linked trace (checkStraightLine_permitted exactCode), step, ret, status.trans go.running,
    sp, regs, trace⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem subtraction_execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 11) (a b : Operand) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.sub, i, a, b⟩ s)
    (canA : reduced (operandValue (layout c.cpu) s.mem a)) (canB : reduced (operandValue (layout c.cpu) s.mem b)) :
    let out := BlsFp2Sub.ARM64.execute s
    ∃ events, LinkedExecution base s events out ∧
      StageEffect (layout c.cpu) ⟨.sub, i, a, b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧
      RegisterFrame keepPlatform s out ∧
      Replay ((Image.ofCallee .sub).program base) s BlsFp2Sub.ARM64.code events out := by
  have permissions := binary_access c i a b ctx go.left (go.right (by simp [Stage.callee])) go.output canA canB
  have lower := subtraction_operands go.pc permissions false
  have upper := subtraction_operands go.pc permissions true
  have pcZero : s.pc + BitVec.ofNat 64 (BlsFp2Sub.ARM64.phaseStart false) = s.pc :=
    BitVec.add_zero s.pc
  rw [pcZero] at lower
  have pool : BlsFp2Sub.ARM64.constantAddr false s = (constantPool base).base := by
    have p := subtract_pool go.pc false
    rw [pcZero] at p
    exact p
  have upperUse : BlsFp2Sub.ARM64.SecondCoefficient s :=
    ⟨upper, permissions.earlierLeft, permissions.earlierRight,
      fun j => by rw [pool]; exact permissions.earlierPool j⟩
  obtain ⟨written, ret, sp, status⟩ := BlsFp2Sub.ARM64.serial s go.running lower upperUse
  let answer := BlsFp2Sub.subtractCoefficients
    (readFp2 s.mem (s.readReg64 .x1)) (readFp2 s.mem (s.readReg64 .x2))
  have mem : (BlsFp2Sub.ARM64.execute s).mem = storePair s.mem (s.readReg64 .x0) answer := written
  have exactCode : checkStraightLine (routineImage BlsFp2Sub.arm64Instructions) 0 BlsFp2Sub.ARM64.code = true := by
    decide +kernel
  have atEntry : s.pc = ((Image.ofCallee .sub).program base).base + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]
    exact go.pc.trans (callee_location base .sub).symm
  obtain ⟨events, replay⟩ := fragment_replay exactCode atEntry (placed (Image.ofCallee .sub)) (status.trans go.running)
  have trace : Replay ((Image.ofCallee .sub).program base) s BlsFp2Sub.ARM64.code events (BlsFp2Sub.ARM64.execute s) := replay
  have dst : s.readReg64 .x0 = (workSlot (layout c.cpu) i).base := go.output
  have step : StageEffect (layout c.cpu) ⟨.sub, i, a, b⟩ s.mem (BlsFp2Sub.ARM64.execute s).mem := by
    have destValid := workSlot_valid (layout_valid c) i
    constructor
    · change (readFp2 (BlsFp2Sub.ARM64.execute s).mem ((workSlot (layout c.cpu) i).base)).values = _
      rw [mem, dst]
      exact (congrArg BlsFp2Add.Coefficients.values
        (pair_stored s.mem ((workSlot (layout c.cpu) i).base) answer destValid)).trans (by
        have numeric := BlsFp2Sub.coefficients_reference _ _ permissions.leftCanonical permissions.rightCanonical
        change answer.values = _ at numeric
        unfold BlsFp2Sub.reference BlsFpSub.reference at numeric
        simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
        simpa only [residue, operandValue, go.left, go.right (by simp [Stage.callee]), BlsFp6Mul.subtract, Crypto.BlsFp2Mul.subtract,
        Crypto.BlsFp2Add.Coefficients.values] using numeric)
    · intro p _ outside
      rw [mem, dst]
      exact pair_outside _ _ _ destValid p outside
  have regs : RegisterFrame keepPlatform s (BlsFp2Sub.ARM64.execute s) :=
    decoded_register_frame _ _ _ (by decide +kernel)
  exact ⟨events, replay_linked trace (checkStraightLine_permitted exactCode), step, ret, status.trans go.running,
    sp, regs, trace⟩

end Crypto.BlsG2Add.ARM64
