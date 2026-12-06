import Proofs.Ed25519PublicKey.RISCV64CallerPointDouble

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

private abbrev op := PointOperation.doubling

private def slotOffset : DataArg → Nat
  | .stack off => off
  | .result off => 496 + off

private theorem relative (p a b : Addr) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := BitVec.add_comm _ _
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

private theorem slotAddr (s : CPU) (localBase : Addr)
    (sp : s.reg 2#5 = localBase) (dest : s.reg 8#5 = localBase + 496#64)
    (a : DataArg) : a.address s = localBase + BitVec.ofNat 64 (slotOffset a) := by
  cases a <;> simp [DataArg.address, DataArg.base, DataArg.offset, sp, dest, slotOffset, BitVec.ofNat_add,
    BitVec.add_assoc]

private theorem doubleSlots (s : CPU) (localBase : Addr)
    (sp : s.reg 2#5 = localBase) (dest : s.reg 8#5 = localBase + 496#64) : PointSlots op s := by
  refine ⟨?_, ?_⟩
  · intro a aHere b bHere diff j
    have allowed : op.slots.all (fun a => op.slots.all (fun b => decide (a = b ∨ ∀ j : Fin 32, 32 ≤
      (BitVec.ofNat 64 (slotOffset a) + BitVec.ofNat 64 j.val - BitVec.ofNat 64 (slotOffset b)).toNat))) =
        true := by decide +kernel
    have test := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allowed a aHere) b bHere)
    rw [slotAddr _ _ sp dest, slotAddr _ _ sp dest, BitVec.add_assoc, relative]
    exact (test.resolve_left diff) j
  · intro a aHere j
    have allowed : op.slots.all (fun a => decide (∀ j : Fin 32, 64 ≤
      (BitVec.ofNat 64 (slotOffset a) + BitVec.ofNat 64 j.val - (-64#64)).toNat)) =
        true := by decide +kernel
    rw [slotAddr _ _ sp dest, sp, BitVec.sub_eq_add_neg localBase 64#64, BitVec.add_assoc, relative]
    exact (of_decide_eq_true (List.all_eq_true.mp allowed a aHere)) j

private theorem doubleOperands_shape (s : CPU) :
    pointOperands op s = execute (snapshotCode 11#5 0 16) (pointDestination op s) := rfl

private theorem doubleTarget_shape (s : CPU) :
    pointDestination op s = execute pointTargetCode (pointSaved op s) := rfl

private theorem doubleSaved_shape (s : CPU) :
    pointSaved op s = execute (callerEnter 384) s := rfl

private theorem doubleTargetPointers (u : CPU) :
    (execute pointTargetCode u).reg 2#5 = u.reg 2#5 ∧
    (execute pointTargetCode u).reg 8#5 = u.reg 10#5 ∧
    (execute pointTargetCode u).reg 11#5 = u.reg 11#5 ∧
    (execute pointTargetCode u).mem = u.mem ∧
    (execute pointTargetCode u).pc = u.pc + 2#64 := by
  simp (config := {decide := true}) [pointTargetCode, execute, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem doubleOperandPC (s : CPU) :
    (pointOperands op s).pc = s.pc + BitVec.ofNat 64 (callStart op 0) := by
  have snapshot := pointSnapshot_pc (pointDestination op s) 11#5 0 16
  have move : (pointDestination op s).pc = (pointSaved op s).pc + 2#64 := by
    rw [doubleTarget_shape]
    exact (doubleTargetPointers (pointSaved op s)).2.2.2.2
  have save : (pointSaved op s).pc = s.pc + 28#64 := by
    rw [doubleSaved_shape]
    exact (caller_enter_execution s 384).2.1
  rw [doubleOperands_shape, snapshot, move, save]
  simp only [BitVec.add_assoc]
  rfl

private structure DoublePrefixFacts (s : CPU) : Prop where
  stack : (pointDestination op s).reg 2#5 = s.reg 2#5 - 496#64
  src : (pointDestination op s).reg 11#5 = s.reg 2#5
  dst : (pointDestination op s).reg 8#5 = s.reg 10#5
  base : snapshotBase (pointDestination op s) 0 = s.reg 2#5 - 496#64
  snapshot : SnapshotDisjoint (pointDestination op s) 11#5 0
  pc : (pointOperands op s).pc = s.pc + BitVec.ofNat 64 (callStart op 0)
  memory : (pointDestination op s).mem = (pointSaved op s).mem

attribute [local irreducible] pointOperands pointDestination pointSaved

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
private theorem doublePrefixFacts (s : CPU) (src : s.reg 11#5 = s.reg 2#5) : DoublePrefixFacts s := by
  let write := pointDestination op s
  let frame := s.reg 2#5 - 496#64
  have enter := caller_enter_execution s 384
  have savedRegs : (pointSaved op s).regs = (s.put 2#5 frame).regs := by rw [doubleSaved_shape]; exact enter.1
  have saved (r : Crypto.RISCV64.Reg) (other : r ≠ 2#5) (nonzero : r ≠ 0#5) :
      (pointSaved op s).reg r = s.reg r := by
    unfold CPU.reg
    rw [savedRegs]
    change (s.put 2#5 frame).reg r = s.reg r
    rw [Crypto.RISCV64.reg_put, if_neg other, if_neg (show r ≠ 0 from nonzero)]
  have shape := doubleTargetPointers (pointSaved op s)
  rw [← doubleTarget_shape] at shape
  have writeSP : write.reg 2#5 = frame := by
    refine shape.1.trans ?_
    unfold CPU.reg
    rw [savedRegs]
    change (s.put 2#5 frame).reg 2#5 = _
    simp
  have writeSrc : write.reg 11#5 = s.reg 2#5 := shape.2.2.1.trans ((saved _ (by decide) (by decide)).trans src)
  have writeDest : write.reg 8#5 = s.reg 10#5 := shape.2.1.trans (saved _ (by decide) (by decide))
  have layout : frame + 496#64 = s.reg 2#5 := BitVec.sub_add_cancel _ _
  have base : snapshotBase write 0 = frame := by rw [snapshotBase, writeSP, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have snapshot : SnapshotDisjoint write 11#5 0 := by
    intro i j
    rw [writeSrc, ← layout, base, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm frame, BitVec.add_sub_cancel]
    exact (show ∀ (i : Fin 16) (j : Fin 8), 128 ≤
      (496#64 + (wordOffset i.val + BitVec.ofNat 64 j.val)).toNat by decide +kernel) i j
  refine ⟨writeSP, writeSrc, writeDest, base, snapshot, ?_, shape.2.2.2.1⟩
  exact doubleOperandPC s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem doubleCoreInput_fromPointers (s : CPU) (even : s.pc.toNat % 2 = 0)
    (dest : s.reg 10#5 = s.reg 2#5) (src : s.reg 11#5 = s.reg 2#5) : PointCoreInput op s := by
  let write := pointDestination op s
  let operands := pointOperands op s
  let frame := s.reg 2#5 - 496#64
  have origins := doublePrefixFacts s src
  have copy : PointSnapshot write operands 11#5 0 16 := by
    rw [show operands = _ from doubleOperands_shape s]
    exact snapshot_effect write 11#5 (by decide) 0 16 (by decide) origins.snapshot
  have startSP : operands.reg 2#5 = frame := (copy.preserved _ (by decide)).trans origins.stack
  have destination : operands.reg 8#5 = s.reg 10#5 := (copy.preserved _ (by decide)).trans origins.dst
  have operation : op ≠ .addition := by intro h; cases h
  have slots := doubleSlots operands frame startSP (destination.trans (dest.trans (BitVec.sub_add_cancel (s.reg 2#5) 496#64).symm))
  refine ⟨even, origins.snapshot, fun h => (operation h).elim, slots, ?_, origins.pc, ?_,
    fun h => (operation h).elim, destination⟩
  · constructor
    intro i impossible
    have notLiteral : ∀ i : Fin op.callCount, (match (op.callAt i.val).right with
      | .data _ => true | .twiceCoefficient => false) = true := by decide +kernel
    have h := notLiteral i
    rw [impossible] at h
    cases h
  · have word : pointAt operands (snapshotBase write 0) = pointAt write (write.reg 11#5) := by
      rw [show operands = _ from doubleOperands_shape s]
      exact snapshot_reference write 11#5 (by decide) 0 origins.snapshot
    have cap : pointAt operands frame = pointAt write (s.reg 2#5) :=
      (congrArg (pointAt operands) (show snapshotBase write 0 = frame from origins.base).symm).trans
        (word.trans (congrArg (pointAt write) origins.src))
    refine (congrArg (pointAt operands) startSP).trans (cap.trans ?_)
    rw [src]
    apply pointAt_agrees s write
    intro j
    rw [origins.memory, doubleSaved_shape, (caller_enter_execution s 384).2.2]
    apply writeWords_outside
    change 104 ≤ (s.reg 2#5 + BitVec.ofNat 64 j.val - (s.reg 2#5 - 112#64)).toNat
    rw [BitVec.sub_eq_add_neg (s.reg 2#5) 112#64, relative]
    exact (show ∀ j : Fin 128, 104 ≤ (BitVec.ofNat 64 j.val - (-112#64)).toNat by decide +kernel) j

end Crypto.Ed25519.PublicKey.RISCV64
