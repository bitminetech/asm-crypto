import Proofs.BlsFp6Inverse.ARMAddSubAccess

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform storePair pair_outside pair_stored)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

attribute [local irreducible] runDecoded


set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem add_run {base : Address} (c : Invocation base) {s : State} {offset}
    (i : Fin 8) (a b : Operand) (here : Entered base c.cpu s ⟨i, .add a b⟩ offset)
    (ctx : Context base c.cpu s)
    (readA : a.group ≠ .result) (readB : b.group ≠ .result)
    (canonA : reduced (read (layout c.cpu) s.mem a)) (canonB : reduced (read (layout c.cpu) s.mem b)) :
    let out := Crypto.BlsFp2Add.ARM64.execute s
    ∃ events, ChildResult base c.cpu s out ⟨i, .add a b⟩ events ∧
      Replay (imageAt base .add) s Crypto.BlsFp2Add.ARM64.code events out := by
  let dst := Operand.work i
  let out := Crypto.BlsFp2Add.ARM64.execute s
  have x0 := here.argument0 dst rfl
  have x1 := here.argument1 a rfl
  have x2 := here.argument2 b rfl
  have access := binary_access c dst a b ctx x1 x2 x0 readA readB
    (Operand.work_writable i) canonA canonB
  have lower := addition_operands here.pc access false
  have upper := addition_operands here.pc access true
  have pcZero : s.pc + BitVec.ofNat 64 (Crypto.BlsFp2Add.ARM64.phaseStart false) = s.pc := BitVec.add_zero s.pc
  rw [pcZero] at lower
  have pool : Crypto.BlsFp2Add.ARM64.constantAddr false s = (scalarPool base).base := by
    have atPool := add_pool here.pc false
    rw [pcZero] at atPool
    exact atPool
  have upperUse : Crypto.BlsFp2Add.ARM64.SecondCoefficient s :=
    ⟨upper, access.earlierLeft, access.earlierRight, fun j => by rw [pool]; exact access.earlierPool j⟩
  obtain ⟨written, ret, sp, status⟩ := Crypto.BlsFp2Add.ARM64.serial s here.live lower upperUse
  let answer := Crypto.BlsFp2Add.addCoefficients
    (readFp2 s.mem (s.readReg64 .x1)) (readFp2 s.mem (s.readReg64 .x2))
  have memory : out.mem = storePair s.mem (s.readReg64 .x0) answer := written
  have exactCode : checkStraightLine (routineImage Crypto.BlsFp2Add.arm64Instructions)
      0 Crypto.BlsFp2Add.ARM64.code = true := by decide +kernel
  have atEntry : s.pc = (imageAt base .add).base + BitVec.ofNat 64 0 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using here.pc
  obtain ⟨events, replay⟩ := fragment_replay exactCode atEntry (ctx.loaded .add) (status.trans here.live)
  have valid := dst.valid (valid_layout c)
  have keeps (p : Address) (_ : ¬(layout c.cpu).child.Contains p)
      (outside : ¬(dst.region (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [memory, x0]
    exact pair_outside _ _ _ valid p outside
  have regs : RegisterFrame keepPlatform s out :=
    decoded_register_frame _ _ _ (by decide +kernel)
  have exactReplay : Replay (imageAt base .add) s Crypto.BlsFp2Add.ARM64.code events out := replay
  have path : LinkedExecution (imageAt base) s events out :=
    @replay_linked Image (imageAt base) .add s out Crypto.BlsFp2Add.ARM64.code events exactReplay
      (checkStraightLine_permitted exactCode)
  refine ⟨events, ⟨path,
    ⟨?_, ?_⟩, keeps, ret, status.trans here.live, sp, regs⟩, exactReplay⟩
  · change (readFp2 out.mem (dst.address (layout c.cpu))).values = _
    rw [memory, x0]
    apply (congrArg Crypto.BlsFp2Add.Coefficients.values
      (pair_stored s.mem (dst.address (layout c.cpu)) answer valid)).trans
    have numeric := Crypto.BlsFp2Add.coefficients_reference _ _ access.leftCanonical access.rightCanonical
    change answer.values = _ at numeric
    unfold Crypto.BlsFp2Add.reference Crypto.BlsFpAdd.reference at numeric
    simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
    simpa only [Operation.concrete, read, x1, x2, Crypto.BlsFp6Mul.add,
      Crypto.BlsFp6Mul.subtract, Crypto.BlsFp2Mul.subtract, Crypto.BlsFp2Add.Coefficients.values] using numeric
  · intro op other
    exact preserves_read (valid_layout c) other.symm keeps


set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem subtract_run {base : Address} (c : Invocation base) {s : State} {offset}
    (i : Fin 8) (a b : Operand) (here : Entered base c.cpu s ⟨i, .subtract a b⟩ offset)
    (ctx : Context base c.cpu s)
    (readA : a.group ≠ .result) (readB : b.group ≠ .result)
    (canonA : reduced (read (layout c.cpu) s.mem a)) (canonB : reduced (read (layout c.cpu) s.mem b)) :
    let out := Crypto.BlsFp2Sub.ARM64.execute s
    ∃ events, ChildResult base c.cpu s out ⟨i, .subtract a b⟩ events ∧
      Replay (imageAt base .subtract) s Crypto.BlsFp2Sub.ARM64.code events out := by
  let dst := Operand.work i
  let out := Crypto.BlsFp2Sub.ARM64.execute s
  have x0 := here.argument0 dst rfl
  have x1 := here.argument1 a rfl
  have x2 := here.argument2 b rfl
  have access := binary_access c dst a b ctx x1 x2 x0 readA readB
    (Operand.work_writable i) canonA canonB
  have lower := subtraction_operands here.pc access false
  have upper := subtraction_operands here.pc access true
  have pcZero : s.pc + BitVec.ofNat 64 (Crypto.BlsFp2Sub.ARM64.phaseStart false) = s.pc := BitVec.add_zero s.pc
  rw [pcZero] at lower
  have pool : Crypto.BlsFp2Sub.ARM64.constantAddr false s = (scalarPool base).base := by
    have atPool := subtract_pool here.pc false
    rw [pcZero] at atPool
    exact atPool
  have upperUse : Crypto.BlsFp2Sub.ARM64.SecondCoefficient s :=
    ⟨upper, access.earlierLeft, access.earlierRight, fun j => by rw [pool]; exact access.earlierPool j⟩
  obtain ⟨written, ret, sp, status⟩ := Crypto.BlsFp2Sub.ARM64.serial s here.live lower upperUse
  let answer := Crypto.BlsFp2Sub.subtractCoefficients
    (readFp2 s.mem (s.readReg64 .x1)) (readFp2 s.mem (s.readReg64 .x2))
  have memory : out.mem = storePair s.mem (s.readReg64 .x0) answer := written
  have exactCode : checkStraightLine (routineImage Crypto.BlsFp2Sub.arm64Instructions)
      0 Crypto.BlsFp2Sub.ARM64.code = true := by decide +kernel
  have atEntry : s.pc = (imageAt base .subtract).base + BitVec.ofNat 64 0 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using here.pc
  obtain ⟨events, replay⟩ := fragment_replay exactCode atEntry (ctx.loaded .subtract) (status.trans here.live)
  have valid := dst.valid (valid_layout c)
  have keeps (p : Address) (_ : ¬(layout c.cpu).child.Contains p)
      (outside : ¬(dst.region (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [memory, x0]
    exact pair_outside _ _ _ valid p outside
  have regs : RegisterFrame keepPlatform s out :=
    decoded_register_frame _ _ _ (by decide +kernel)
  have exactReplay : Replay (imageAt base .subtract) s Crypto.BlsFp2Sub.ARM64.code events out := replay
  have path : LinkedExecution (imageAt base) s events out :=
    @replay_linked Image (imageAt base) .subtract s out Crypto.BlsFp2Sub.ARM64.code events exactReplay
      (checkStraightLine_permitted exactCode)
  refine ⟨events, ⟨path,
    ⟨?_, ?_⟩, keeps, ret, status.trans here.live, sp, regs⟩, exactReplay⟩
  · change (readFp2 out.mem (dst.address (layout c.cpu))).values = _
    rw [memory, x0]
    apply (congrArg Crypto.BlsFp2Add.Coefficients.values
      (pair_stored s.mem (dst.address (layout c.cpu)) answer valid)).trans
    have numeric := Crypto.BlsFp2Sub.coefficients_reference _ _ access.leftCanonical access.rightCanonical
    change answer.values = _ at numeric
    unfold Crypto.BlsFp2Sub.reference Crypto.BlsFpSub.reference at numeric
    simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
    simpa only [Operation.concrete, read, x1, x2, Crypto.BlsFp6Mul.add,
      Crypto.BlsFp6Mul.subtract, Crypto.BlsFp2Mul.subtract, Crypto.BlsFp2Add.Coefficients.values] using numeric
  · intro op other
    exact preserves_read (valid_layout c) other.symm keeps

end Crypto.BlsFp6Inverse.ARM64
