import Proofs.Ed25519PublicKey.RISCV64CallerPointCore
import Proofs.Ed25519PublicKey.RISCV64CallerPointDouble
import Proofs.Ed25519PublicKey.RISCV64PointFrameGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (linkedTwiceCoefficient)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (address_reconstruct)

private abbrev add := PointOperation.addition

structure PointAddLiteralInput (s : CPU) : Prop where
  value : fieldAt s (s.pc + 3080#64) = linkedTwiceCoefficient
  localAway : ∀ j : Fin 32, 752 ≤
    (s.pc + 3080#64 + BitVec.ofNat 64 j.val - (s.reg 2#5 - 752#64)).toNat
  outputAway : ∀ j : Fin 32, 128 ≤
    (s.pc + 3080#64 + BitVec.ofNat 64 j.val - (s.reg 2#5 + 128#64)).toNat

private theorem innerDifference (p a b : Addr) : p + a - (p + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a = a + p := BitVec.add_comm _ _
    _ = ((a - b) + b) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

private theorem readyRegisters (s : CPU) :
    let u := pointDestination add s
    u.reg 2#5 = s.reg 2#5 - 688#64 ∧ u.reg 8#5 = s.reg 10#5 ∧
      u.reg 11#5 = s.reg 11#5 ∧ u.reg 12#5 = s.reg 12#5 ∧ u.mem = (pointSaved add s).mem := by
  have target (u : CPU) :
      (execute pointTargetCode u).reg 8#5 = u.reg 10#5 ∧ (execute pointTargetCode u).mem = u.mem := by
    simp (config := {decide := true}) [pointTargetCode, execute, Crypto.Poly1305.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.advance, CPU.put, CPU.reg]
  have stack : (pointSaved add s).reg 2#5 = s.reg 2#5 - 688#64 := by
    unfold CPU.reg
    rw [(pointSaves add s).1]
    change (s.put 2#5 (reservedStack s 576)).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put, if_pos rfl]
    rfl
  exact ⟨(pointTarget_keeps (pointSaved add s) 2#5 (by decide)).trans stack,
    (target (pointSaved add s)).1.trans (pointCoreSave_keeps add s 10#5 (by decide)),
    (pointTarget_keeps (pointSaved add s) 11#5 (by decide)).trans (pointCoreSave_keeps add s 11#5 (by decide)),
    (pointTarget_keeps (pointSaved add s) 12#5 (by decide)).trans (pointCoreSave_keeps add s 12#5 (by decide)),
    (target (pointSaved add s)).2⟩

private theorem pointAddFirst_pc (s : CPU) :
    (pointLeft add s).pc = s.pc + 154#64 := by
  have h : (pointLeft add s).pc = (pointDestination add s).pc + 96#64 :=
    pointSnapshot_pc (pointDestination add s) 11#5 0 16
  rw [h, pointDestination_pc add s, pointCoreSaved_pc add s]
  simp only [BitVec.add_assoc]
  rfl

private theorem pointAddOperands_pc (s : CPU) :
    (pointOperands add s).pc = s.pc + BitVec.ofNat 64 (callStart add 0) := by
  have h : (pointOperands add s).pc = (pointLeft add s).pc + 96#64 :=
    pointSnapshot_pc (pointLeft add s) 12#5 128 16
  rw [h, pointAddFirst_pc, BitVec.add_assoc]
  rfl

private theorem addSaved_preservesInput (s : CPU) (off : Nat) (either : off = 0 ∨ off = 256) :
    pointAt (pointDestination add s) (s.reg 2#5 + BitVec.ofNat 64 off) =
      pointAt s (s.reg 2#5 + BitVec.ofNat 64 off) := by
  apply pointAt_agrees
  intro j
  rw [(readyRegisters s).2.2.2.2, (pointSaves add s).2]
  apply writeWords_outside
  change 104 ≤ (s.reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val - (s.reg 2#5 - 112#64)).toNat
  rw [BitVec.sub_eq_add_neg (s.reg 2#5) 112#64, BitVec.add_assoc, innerDifference]
  rcases either with rfl | rfl
  · exact (show ∀ j : Fin 128, 104 ≤ (BitVec.ofNat 64 0 + BitVec.ofNat 64 j.val - (-112#64)).toNat by decide +kernel) j
  · exact (show ∀ j : Fin 128, 104 ≤ (BitVec.ofNat 64 256 + BitVec.ofNat 64 j.val - (-112#64)).toNat by decide +kernel) j

private def addSlotOffset : DataArg → Nat
  | .stack off => off
  | .result off => 816 + off

private theorem addSlotAt (u : CPU) (frame : Addr)
    (sp : u.reg 2#5 = frame) (dest : u.reg 8#5 = frame + 816#64) (slot : DataArg) :
    slot.address u = frame + BitVec.ofNat 64 (addSlotOffset slot) := by
  cases slot <;> simp [addSlotOffset, DataArg.address, DataArg.base, DataArg.offset, sp, dest,
    BitVec.ofNat_add, BitVec.add_assoc]

private def addSlotExtent : DataArg → Nat
  | .stack _ => 576
  | .result _ => 128

private theorem addSlotBounds (a : DataArg) (ha : a ∈ add.slots) :
    a.offset % 32 = 0 ∧
      a.offset + 32 ≤ addSlotExtent a := by
  have all : add.slots.all (fun a => decide (a.offset % 32 = 0 ∧
    a.offset + 32 ≤ addSlotExtent a)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all a ha)

private theorem addSlotDistance (a b : DataArg) (ha : a ∈ add.slots) (hb : b ∈ add.slots) (diff : a ≠ b) :
    addSlotOffset a + 32 ≤ addSlotOffset b ∨ addSlotOffset b + 32 ≤ addSlotOffset a := by
  have left := addSlotBounds a ha
  have right := addSlotBounds b hb
  cases a <;> cases b <;> simp only [DataArg.offset, addSlotExtent, addSlotOffset] at left right ⊢
  · have neq : _ ≠ _ := fun same => diff (congrArg DataArg.stack same)
    omega
  · omega
  · omega
  · have neq : _ ≠ _ := fun same => diff (congrArg DataArg.result same)
    omega

private theorem addSlotFits (a : DataArg) (ha : a ∈ add.slots) : addSlotOffset a ≤ 1024 := by
  have bounds := (addSlotBounds a ha).2
  cases a <;> simp only [addSlotOffset, addSlotExtent, DataArg.offset] at bounds ⊢ <;> omega

private theorem offsetDistance (frame : Addr) (a b : Nat) (ordered : b ≤ a) (small : a < 2^64) :
    (frame + BitVec.ofNat 64 a - (frame + BitVec.ofNat 64 b)).toNat = a - b := by
  rw [innerDifference, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) ordered,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem addSlots (u : CPU) (frame : Addr) (sp : u.reg 2#5 = frame)
    (dest : u.reg 8#5 = frame + 816#64) : PointSlots add u := by
  constructor
  · intro a ha b hb diff j
    rw [addSlotAt _ _ sp dest, addSlotAt _ _ sp dest, BitVec.add_assoc, ← BitVec.ofNat_add]
    have bound := j.isLt
    have fits := addSlotFits b hb
    have fitA := addSlotFits a ha
    rcases addSlotDistance a b ha hb diff with left | right
    · exact wrappedStackOffset frame _ _ 32 (by omega) fits (by decide)
    · rw [offsetDistance frame _ _ (by omega) (by omega)]
      omega
  · intro a ha j
    rw [addSlotAt _ _ sp dest, sp, BitVec.sub_eq_add_neg frame 64#64, BitVec.add_assoc, ← BitVec.ofNat_add,
      innerDifference]
    have fitA := addSlotFits a ha
    rw [BitVec.sub_eq_add_neg, BitVec.neg_neg, ← show BitVec.ofNat 64 64 = 64#64 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega

private theorem subSpan {p start : Addr} {bytes off width : Nat}
    (separate : bytes ≤ (p - start).toNat) (fits : off + width ≤ bytes) :
    width ≤ (p - (start + BitVec.ofNat 64 off)).toNat := by
  let n := (p - start).toNat
  have nBound : n < 2 ^ 64 := (p - start).isLt
  have pos : start + BitVec.ofNat 64 n = p := address_reconstruct _ _
  rw [← pos, innerDifference, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem coefficientAddressOfAdd (s u : CPU) (i : Fin add.callCount)
    (pc : u.pc = s.pc + BitVec.ofNat 64 (callStart add i.val))
    (has : (add.callAt i.val).right = .twiceCoefficient) :
    coefficientArgument (add.callAt i.val) u = s.pc + 3080#64 := by
  have statics : ∀ i : Fin add.callCount, (match (add.callAt i.val).right with
    | .data _ => true
    | .twiceCoefficient => decide (
        BitVec.ofNat 64 (callStart add i.val) +
          BitVec.ofNat 64 (((add.callAt i.val).destination.setup 10#5).width +
            ((add.callAt i.val).left.setup 11#5).width) + 0x1000#64 - 0x53c#64 = 3080#64)) = true :=
    by decide +kernel
  have rel := statics i
  rw [has] at rel
  unfold coefficientArgument
  rw [pc]
  calc
    _ = s.pc + (BitVec.ofNat 64 (callStart add i.val) +
      BitVec.ofNat 64 (((add.callAt i.val).destination.setup 10#5).width +
        ((add.callAt i.val).left.setup 11#5).width) + 0x1000#64 - 0x53c#64) := by
          simp only [BitVec.sub_eq_add_neg]
          ac_rfl
    _ = _ := congrArg (s.pc + ·) (of_decide_eq_true rel)

private structure AddSnapshotFacts (s : CPU) : Prop where
  left : SnapshotDisjoint (pointDestination add s) 11#5 0
  right : SnapshotDisjoint (pointLeft add s) 12#5 128
  leftStack : (pointLeft add s).reg 2#5 = s.reg 2#5 - 688#64
  stack : (pointOperands add s).reg 2#5 = s.reg 2#5 - 688#64
  dest : (pointOperands add s).reg 8#5 = s.reg 10#5
  beforeLeft : (pointDestination add s).mem = (pointSaved add s).mem
  leftCopy : PointSnapshot (pointDestination add s) (pointLeft add s) 11#5 0 16
  rightCopy : PointSnapshot (pointLeft add s) (pointOperands add s) 12#5 128 16

private theorem disjointAddLeft (s : CPU) (source : s.reg 11#5 = s.reg 2#5) :
    SnapshotDisjoint (pointDestination add s) 11#5 0 := by
  let q := pointDestination add s
  let frame := s.reg 2#5 - 688#64
  have regs := readyRegisters s
  have src : q.reg 11#5 = frame + 688#64 :=
    regs.2.2.1.trans (source.trans (BitVec.sub_add_cancel _ _).symm)
  have dst : snapshotBase q 0 = frame := by
    rw [snapshotBase, show q.reg 2#5 = frame from regs.1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  intro i j
  rw [src, dst, BitVec.add_assoc frame, BitVec.add_assoc frame, BitVec.add_comm frame, BitVec.add_sub_cancel]
  exact (show ∀ i : Fin 16, ∀ j : Fin 8, 128 ≤
    (688#64 + wordOffset i.val + BitVec.ofNat 64 j.val).toNat by decide +kernel) i j

private theorem disjointAddRight (s : CPU)
    (stack : (pointLeft add s).reg 2#5 = s.reg 2#5 - 688#64)
    (source : (pointLeft add s).reg 12#5 = s.reg 2#5 + 256#64) :
    SnapshotDisjoint (pointLeft add s) 12#5 128 := by
  let q := pointLeft add s
  let frame := s.reg 2#5 - 688#64
  have r : q.reg 12#5 = frame + 944#64 := by
    rw [show q.reg 12#5 = _ from source]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  intro i j
  change 128 ≤ (q.reg 12#5 + wordOffset i.val + BitVec.ofNat 64 j.val - (q.reg 2#5 + 128#64)).toNat
  rw [r, show q.reg 2#5 = frame from stack, BitVec.add_assoc frame, BitVec.add_assoc frame, innerDifference]
  exact (show ∀ i : Fin 16, ∀ j : Fin 8, 128 ≤
    (944#64 + wordOffset i.val + BitVec.ofNat 64 j.val - 128#64).toNat by decide +kernel) i j

set_option maxRecDepth 8192 in
private theorem addSnapshotFacts (s : CPU) (left : s.reg 11#5 = s.reg 2#5)
    (right : s.reg 12#5 = s.reg 2#5 + 256#64) : AddSnapshotFacts s := by
  let ready := pointDestination add s
  let a := pointLeft add s
  let b := pointOperands add s
  have regs := readyRegisters s
  have aSep := disjointAddLeft s left
  have snapA : PointSnapshot ready a 11#5 0 16 := snapshot_effect _ _ (by decide) _ _ (by decide) aSep
  have aStack : a.reg 2#5 = s.reg 2#5 - 688#64 := (snapA.preserved _ (by decide)).trans regs.1
  have aSrc : a.reg 12#5 = s.reg 2#5 + 256#64 :=
    (snapA.preserved _ (by decide)).trans (regs.2.2.2.1.trans right)
  have bSep := disjointAddRight s aStack aSrc
  have snapB : PointSnapshot a b 12#5 128 16 := snapshot_effect _ _ (by decide) _ _ (by decide) bSep
  exact ⟨aSep, bSep, aStack, (snapB.preserved _ (by decide)).trans aStack,
    (snapB.preserved _ (by decide)).trans ((snapA.preserved _ (by decide)).trans regs.2.1),
    regs.2.2.2.2, snapA, snapB⟩

private theorem addSnapshots_left (s : CPU) (facts : AddSnapshotFacts s) (source : s.reg 11#5 = s.reg 2#5) :
    pointAt (pointOperands add s) ((pointOperands add s).reg 2#5) = pointAt s (s.reg 11#5) := by
  let write := pointDestination add s
  let a := pointLeft add s
  let b := pointOperands add s
  let frame := s.reg 2#5 - 688#64
  have wrSP : write.reg 2#5 = frame := (readyRegisters s).1
  have base : snapshotBase write 0 = frame := by rw [snapshotBase, wrSP, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have captured : pointAt a (snapshotBase write 0) = pointAt write (write.reg 11#5) :=
    snapshot_reference write 11#5 (by decide) 0 facts.left
  have joined : pointAt b frame = pointAt a frame := by
    apply pointAt_agrees
    intro j
    rw [show b.mem = _ from facts.rightCopy.memory, snapshotBase, show a.reg 2#5 = frame from facts.leftStack]
    apply writeWords_outside
    rw [innerDifference]
    exact (show ∀ j : Fin 128, 128 ≤ (BitVec.ofNat 64 j.val - 128#64).toNat by decide +kernel) j
  have equal : pointAt write (write.reg 11#5) = pointAt s (s.reg 11#5) := by
    rw [show write.reg 11#5 = _ from (readyRegisters s).2.2.1, source]
    have h := addSaved_preservesInput s 0 (.inl rfl)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  rw [show b.reg 2#5 = frame from facts.stack, joined, ← base, captured]
  exact equal

private theorem addSnapshots_right (s : CPU) (facts : AddSnapshotFacts s) (source : s.reg 12#5 = s.reg 2#5 + 256#64) :
    pointAt (pointOperands add s) ((pointOperands add s).reg 2#5 + 128#64) = pointAt s (s.reg 12#5) := by
  let write := pointDestination add s
  let a := pointLeft add s
  let b := pointOperands add s
  let frame := s.reg 2#5 - 688#64
  have aSrc : a.reg 12#5 = s.reg 12#5 :=
    (facts.leftCopy.preserved _ (by decide)).trans (readyRegisters s).2.2.2.1
  have held : pointAt a (s.reg 12#5) = pointAt write (s.reg 12#5) := by
    apply pointAt_agrees
    intro j
    rw [show a.mem = _ from facts.leftCopy.memory, snapshotBase,
      show write.reg 2#5 = frame from (readyRegisters s).1, BitVec.add_zero, source]
    apply writeWords_outside
    have src : s.reg 2#5 + 256#64 = frame + 944#64 := by
      simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [src, BitVec.add_assoc frame, BitVec.add_comm frame, BitVec.add_sub_cancel]
    exact (show ∀ j : Fin 128, 128 ≤ (944#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
  have captured : pointAt b (snapshotBase a 128) = pointAt a (a.reg 12#5) :=
    snapshot_reference a 12#5 (by decide) 128 facts.right
  have dst : b.reg 2#5 + 128#64 = snapshotBase a 128 := by
    rw [show b.reg 2#5 = frame from facts.stack, snapshotBase, show a.reg 2#5 = frame from facts.leftStack]
  rw [dst, captured, aSrc, held, source]
  exact addSaved_preservesInput s 256 (.inr rfl)

private theorem localAddress (sp : Addr) (off remaining : Nat) (eq : off + remaining = 752) :
    sp - 752#64 + BitVec.ofNat 64 off = sp - BitVec.ofNat 64 remaining := by
  have total : 752#64 = BitVec.ofNat 64 remaining + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, Nat.add_comm remaining off, eq]
  rw [total, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
private theorem addLiteral_keptThroughSnapshots (s : CPU) (snap : AddSnapshotFacts s)
    (literal : PointAddLiteralInput s) (j : Fin 32) :
    (pointOperands add s).mem.cells (s.pc + 3080#64 + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.pc + 3080#64 + BitVec.ofNat 64 j.val) := by
  let p := s.pc + 3080#64 + BitVec.ofNat 64 j.val
  let floor := s.reg 2#5 - 752#64
  let frame := s.reg 2#5 - 688#64
  have gap (off bytes : Nat) (fit : off + bytes ≤ 752) :
      bytes ≤ (p - (floor + BitVec.ofNat 64 off)).toNat := subSpan (literal.localAway j) fit
  have before : snapshotBase (pointDestination add s) 0 = floor + BitVec.ofNat 64 64 := by
    rw [snapshotBase, (readyRegisters s).1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (localAddress (s.reg 2#5) 64 688 (by decide)).symm
  have next : snapshotBase (pointLeft add s) 128 = floor + BitVec.ofNat 64 192 := by
    rw [snapshotBase, snap.leftStack, ← localAddress (s.reg 2#5) 64 688 (by decide),
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have saved : savedBase s = floor + BitVec.ofNat 64 640 := (localAddress (s.reg 2#5) 640 112 (by decide)).symm
  change (pointOperands add s).mem.cells p = _
  rw [snap.rightCopy.memory, writeWords_outside _ _ _ _ p (by rw [next]; exact gap 192 128 (by decide)),
    snap.leftCopy.memory, writeWords_outside _ _ _ _ p (by rw [before]; exact gap 64 128 (by decide)),
    snap.beforeLeft, (pointSaves add s).2]
  exact writeWords_outside _ _ _ _ p (by rw [saved]; exact gap 640 104 (by decide))

set_option maxRecDepth 8192 in
private theorem addLiteral_keptThroughCalls (s : CPU) (snap : AddSnapshotFacts s)
    (alignment : s.pc.toNat % 2 = 0) (dst : s.reg 10#5 = s.reg 2#5 + 128#64)
    (literal : PointAddLiteralInput s) :
    CoefficientReads add (pointOperands add s) := by
  let u := pointOperands add s
  let floor := s.reg 2#5 - 752#64
  let src := s.pc + 3080#64
  have pc := pointAddOperands_pc s
  let schedule := pointCallSchedule add s.pc u alignment pc
  constructor
  intro i isLiteral
  let curr := fieldCallsRun add u i.val
  have address : coefficientArgument (add.callAt i.val) curr = src :=
    coefficientAddressOfAdd s curr i (callAtPC add s.pc u alignment pc i.val i.isLt) isLiteral
  have same : fieldAt curr src = fieldAt s src := by
    apply fieldAt_agrees
    intro j
    let p := src + BitVec.ofNat 64 j.val
    have dest (n : Fin add.callCount) : 32 ≤ (p - (add.callAt n.val).destination.address u).toNat := by
      let a := (add.callAt n.val).destination
      have bounds := (addSlotBounds a (callSlots add n).1).2
      change 32 ≤ (p - a.address u).toNat
      cases h : a with
      | stack off =>
        rw [h] at bounds
        change off + 32 ≤ 576 at bounds
        rw [DataArg.address, DataArg.base, DataArg.offset, show u.reg 2#5 = _ from snap.stack,
          ← localAddress (s.reg 2#5) 64 688 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
        exact subSpan (literal.localAway j) (show 64 + off + 32 ≤ 752 by omega)
      | result off =>
        rw [h] at bounds
        rw [DataArg.address, DataArg.base, DataArg.offset, show u.reg 8#5 = _ from snap.dest, dst]
        exact subSpan (literal.outputAway j) (show off + 32 ≤ 128 from bounds)
    have nest : 64 ≤ (p - (u.reg 2#5 - 64#64)).toNat := by
      rw [show u.reg 2#5 = _ from snap.stack, BitVec.sub_sub]
      exact (show 64 ≤ 752 by decide).trans (literal.localAway j)
    exact (pointFieldPrefix_outside add u s.pc p schedule dest nest i.val (Nat.le_of_lt i.isLt)).trans
      (addLiteral_keptThroughSnapshots s snap literal j)
  change fieldAt curr (coefficientArgument (add.callAt i.val) curr) = linkedTwiceCoefficient
  rw [address, same]
  exact literal.value

set_option maxRecDepth 8192 in
theorem addCoreInput_fromPointers (s : CPU) (alignment : s.pc.toNat % 2 = 0)
    (dest : s.reg 10#5 = s.reg 2#5 + 128#64)
    (left : s.reg 11#5 = s.reg 2#5) (right : s.reg 12#5 = s.reg 2#5 + 256#64)
    (literal : PointAddLiteralInput s) : PointCoreInput add s := by
  let operand := pointOperands add s
  let frame := s.reg 2#5 - 688#64
  have snap := addSnapshotFacts s left right
  have destination : operand.reg 8#5 = frame + 816#64 := by
    rw [show operand.reg 8#5 = _ from snap.dest, dest]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact ⟨alignment, snap.left, fun _ => snap.right, addSlots operand frame snap.stack destination,
    addLiteral_keptThroughCalls s snap alignment dest literal, pointAddOperands_pc s,
    addSnapshots_left s snap left, fun _ => addSnapshots_right s snap right, snap.dest⟩

end Crypto.Ed25519.PublicKey.RISCV64
