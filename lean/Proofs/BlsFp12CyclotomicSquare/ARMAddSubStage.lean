import Proofs.BlsFp12CyclotomicSquare.ARMAddSub
import Proofs.BlsFp12MulLine.Values

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform storePair pair_stored pair_outside)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12MulLine (add2_value subtract2_value)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

attribute [local irreducible] runDecoded

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem addition_execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (d : Destination) (a b : Operand) (placed : Loaded base s) (ctx : Context base c.cpu s)
    (go : Located base c.cpu s ⟨d, .add a b⟩)
    (canA : (readFp2 s.mem (a.address (layout c.cpu))).canonical) (canB : (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    let out := BlsFp2Add.ARM64.execute s
    ∃ events, LinkedExecution base s events out ∧
      Step (layout c.cpu) ⟨d, .add a b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧
      RegisterFrame keepPlatform s out ∧
      Replay (Image.program base .addition) s BlsFp2Add.ARM64.code events out := by
  have permissions := binary_access c d a b ctx go.first (go.second b rfl) go.output canA canB
  have lower := addition_operands go.pc permissions false
  have upper := addition_operands go.pc permissions true
  have pcZero : s.pc + BitVec.ofNat 64 (BlsFp2Add.ARM64.phaseStart false) = s.pc :=
    BitVec.add_zero s.pc
  rw [pcZero] at lower
  have pool : BlsFp2Add.ARM64.constantAddr false s = (constants base).base := by
    have p := add_pool go.pc false
    rw [pcZero] at p
    exact p
  have upperUse : BlsFp2Add.ARM64.SecondCoefficient s :=
    ⟨upper, permissions.earlierLeft, permissions.earlierRight,
      fun j => by rw [pool]; exact permissions.earlierPool j⟩
  obtain ⟨written, ret, sp, status⟩ := BlsFp2Add.ARM64.serial s go.live lower upperUse
  let answer := BlsFp2Add.addCoefficients
    (readFp2 s.mem (s.readReg64 .x1)) (readFp2 s.mem (s.readReg64 .x2))
  have mem : (BlsFp2Add.ARM64.execute s).mem = storePair s.mem (s.readReg64 .x0) answer := written
  have exactCode : checkStraightLine (routineImage BlsFp2Add.arm64Instructions) 0 BlsFp2Add.ARM64.code = true := by
    decide +kernel
  have atEntry : s.pc = (Image.program base .addition).base + BitVec.ofNat 64 0 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using go.pc
  obtain ⟨events, replay⟩ := fragment_replay exactCode atEntry (placed.images .addition) (status.trans go.live)
  have trace : Replay (Image.program base .addition) s BlsFp2Add.ARM64.code events (BlsFp2Add.ARM64.execute s) := replay
  have dst : s.readReg64 .x0 = d.address (layout c.cpu) := go.output
  have step : Step (layout c.cpu) ⟨d, .add a b⟩ s.mem (BlsFp2Add.ARM64.execute s).mem := by
    have destValid := d.valid (layout_valid c)
    constructor
    · refine ⟨decode2 (readFp2 s.mem (a.address (layout c.cpu))) + decode2 (readFp2 s.mem (b.address (layout c.cpu))), ?_, ?_⟩
      · cases a <;> cases b <;> rfl
      · rw [mem, dst, pair_stored s.mem (d.address (layout c.cpu)) answer destValid]
        have numeric := BlsFp2Add.coefficients_reference _ _ permissions.leftCanonical permissions.rightCanonical
        have left : s.readReg64 .x1 = a.address (layout c.cpu) := go.first
        have right : s.readReg64 .x2 = b.address (layout c.cpu) := go.second b rfl
        rw [left, right] at numeric
        dsimp only [answer, decode2]
        rw [left, right]
        exact numeric.trans (add2_value _ _ canA canB).symm
    · intro p _ outside
      rw [mem, dst]
      exact pair_outside _ _ _ destValid p outside
  have regs : RegisterFrame keepPlatform s (BlsFp2Add.ARM64.execute s) :=
    decoded_register_frame _ _ _ (by decide +kernel)
  exact ⟨events, Crypto.ARM64.Linked.replay_linked (imageAt := Image.program base) (routine := .addition) trace (checkStraightLine_permitted exactCode), step, ret, status.trans go.live,
    sp, regs, trace⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem subtraction_execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (d : Destination) (a b : Operand) (placed : Loaded base s) (ctx : Context base c.cpu s)
    (go : Located base c.cpu s ⟨d, .subtract a b⟩)
    (canA : (readFp2 s.mem (a.address (layout c.cpu))).canonical) (canB : (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    let out := BlsFp2Sub.ARM64.execute s
    ∃ events, LinkedExecution base s events out ∧
      Step (layout c.cpu) ⟨d, .subtract a b⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧
      RegisterFrame keepPlatform s out ∧
      Replay (Image.program base .subtract) s BlsFp2Sub.ARM64.code events out := by
  have permissions := binary_access c d a b ctx go.first (go.second b rfl) go.output canA canB
  have lower := subtraction_operands go.pc permissions false
  have upper := subtraction_operands go.pc permissions true
  have pcZero : s.pc + BitVec.ofNat 64 (BlsFp2Sub.ARM64.phaseStart false) = s.pc :=
    BitVec.add_zero s.pc
  rw [pcZero] at lower
  have pool : BlsFp2Sub.ARM64.constantAddr false s = (constants base).base := by
    have p := subtract_pool go.pc false
    rw [pcZero] at p
    exact p
  have upperUse : BlsFp2Sub.ARM64.SecondCoefficient s :=
    ⟨upper, permissions.earlierLeft, permissions.earlierRight,
      fun j => by rw [pool]; exact permissions.earlierPool j⟩
  obtain ⟨written, ret, sp, status⟩ := BlsFp2Sub.ARM64.serial s go.live lower upperUse
  let answer := BlsFp2Sub.subtractCoefficients
    (readFp2 s.mem (s.readReg64 .x1)) (readFp2 s.mem (s.readReg64 .x2))
  have mem : (BlsFp2Sub.ARM64.execute s).mem = storePair s.mem (s.readReg64 .x0) answer := written
  have exactCode : checkStraightLine (routineImage BlsFp2Sub.arm64Instructions) 0 BlsFp2Sub.ARM64.code = true := by
    decide +kernel
  have atEntry : s.pc = (Image.program base .subtract).base + BitVec.ofNat 64 0 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using go.pc
  obtain ⟨events, replay⟩ := fragment_replay exactCode atEntry (placed.images .subtract) (status.trans go.live)
  have trace : Replay (Image.program base .subtract) s BlsFp2Sub.ARM64.code events (BlsFp2Sub.ARM64.execute s) := replay
  have dst : s.readReg64 .x0 = d.address (layout c.cpu) := go.output
  have step : Step (layout c.cpu) ⟨d, .subtract a b⟩ s.mem (BlsFp2Sub.ARM64.execute s).mem := by
    have destValid := d.valid (layout_valid c)
    constructor
    · refine ⟨decode2 (readFp2 s.mem (a.address (layout c.cpu))) - decode2 (readFp2 s.mem (b.address (layout c.cpu))), ?_, ?_⟩
      · cases a <;> cases b <;> rfl
      · rw [mem, dst, pair_stored s.mem (d.address (layout c.cpu)) answer destValid]
        have numeric := BlsFp2Sub.coefficients_reference _ _ permissions.leftCanonical permissions.rightCanonical
        have left : s.readReg64 .x1 = a.address (layout c.cpu) := go.first
        have right : s.readReg64 .x2 = b.address (layout c.cpu) := go.second b rfl
        rw [left, right] at numeric
        dsimp only [answer, decode2]
        rw [left, right]
        exact numeric.trans (subtract2_value _ _ canA canB).symm
    · intro p _ outside
      rw [mem, dst]
      exact pair_outside _ _ _ destValid p outside
  have regs : RegisterFrame keepPlatform s (BlsFp2Sub.ARM64.execute s) :=
    decoded_register_frame _ _ _ (by decide +kernel)
  exact ⟨events, Crypto.ARM64.Linked.replay_linked (imageAt := Image.program base) (routine := .subtract) trace (checkStraightLine_permitted exactCode), step, ret, status.trans go.live,
    sp, regs, trace⟩

end Crypto.BlsFp12CyclotomicSquare.ARM64
