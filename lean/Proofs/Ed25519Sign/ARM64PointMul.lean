import Proofs.Ed25519Sign.ARM64HashMemory
import Proofs.Ed25519PointMul.ARM64Equal
import Proofs.Ed25519PublicKey.ReferenceBridge
import Proofs.SHA512OneShot.PermissionView

namespace Crypto.Ed25519.Sign.ARM64.Multiply

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PointMul.ARM64 (Invocation stackRegion inputScalar inputPoint outputPoint roundStack
  RoundWorkspace pointMulProgram doubleBase addBase doubleCode addCode)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice stackRegion_valid regionSlice_valid
  regionSlice_inside regionSlices_disjoint disjoint_subsets)

inductive Slot
  | publicKey
  | nonce

def Slot.stage : Slot → Stage
  | .publicKey => .publicMultiply
  | .nonce => .nonceMultiply

def Slot.scalar : Slot → Nat
  | .publicKey => 0
  | .nonce => 256

theorem setup (slot : Slot) (base : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    entry.pc = base + 2272#64 ∧ entry.sp = s.sp ∧ entry.status = s.status ∧
    entry.readReg64 .x0 = s.sp + BitVec.ofNat 64 slot.scalar ∧ entry.readReg64 .x1 = base + 6048#64 ∧
    entry.readReg64 .x2 = s.sp + 352#64 := by
  have pcEq := congrArg State.pc project
  have spEq := congrArg State.sp project
  have statusEq := congrArg State.status project
  have reg (r : Reg) : entry.readReg64 r = (childEntry slot.stage s).readReg64 r := by
    simpa only [projection_read64] using congrArg (fun st : State => st.readReg64 r) project
  have source := reg .x0
  have input := reg .x1
  have output := reg .x2
  simp only [projection_pc, projection_sp, projection_status] at pcEq spEq statusEq
  cases slot <;>
    simp only [Slot.stage, Slot.scalar, stageStart] at pc pcEq spEq statusEq source input output ⊢ <;>
    simp (config := {decide := true}) [childEntry, callDelta, stageSite, stageSetup, stageStart,
      stageTarget, runDecoded, Crypto.Ed25519.PublicKey.ARM64.linkedBranch,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, evalAddSub, State.readReg64,
      State.readReg, State.writeReg64, State.writeReg, State.advancePC, State.setPC, RegFile.read,
      RegFile.write, addWithCarry64_add, pc, BitVec.add_assoc, Crypto.Ed25519.Sign.ARM64.add,
      Crypto.Ed25519.Sign.ARM64.copy] at pcEq spEq statusEq source input output ⊢ <;>
    exact ⟨pcEq, spEq, statusEq, source, input, output⟩

def basePointRegion (base : Word) : Region := ⟨base + 6048#64, 128⟩

theorem regions (slot : Slot) (base root : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)) (sp : s.sp = root - 576#64)
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    stackRegion entry = regionSlice (localFrame root) 0 1216 ∧
    roundStack { entry with sp := entry.sp - 480#64 } = regionSlice (localFrame root) 0 1120 ∧
    inputPoint entry = basePointRegion base ∧
    inputScalar entry = regionSlice (localFrame root) (1216 + slot.scalar) 32 ∧
    outputPoint entry = regionSlice (localFrame root) (1216 + 352) 128 := by
  obtain ⟨_, stack, _, scalar, point, output⟩ := setup slot base s entry pc project
  have frameBase : (regionSlice (localFrame root) 1216 576).base = s.sp := by
    rw [localFrame, stackRegion_slice _ _ _ _ (by decide), sp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold stackRegion
    rw [stack, sp, localFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  · unfold roundStack
    change (⟨entry.sp - 480#64 - 736#64, 1120⟩ : Region) = _
    rw [stack, sp, localFrame, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub, BitVec.sub_sub]
    rfl
  · unfold inputPoint basePointRegion
    rw [point]
  · unfold inputScalar
    rw [scalar, ← frameBase]
    simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  · unfold outputPoint
    rw [output, ← frameBase]
    simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]

open Crypto.Ed25519

structure ChildImages (base root : Word) (m : Arm64.Memory) : Prop where
  wrapper : (pointMulProgram base).CodeLoaded m
  align : base.toNat % 8 = 0
  doubleSeparate : ∀ p, (localFrame root).Contains p → ¬doubleCode base p
  addSeparate : ∀ p, (localFrame root).Contains p → ¬addCode base p
  coefficientSeparate : (localFrame root).Disjoint (PointAdd.ARM64.coefficientRegion (addBase base))
  doubleText : (PointDouble.ARM64.program (doubleBase base)).CodeLoaded m
  doubleChild : ∀ op, (PointDouble.ARM64.childImage (doubleBase base) op).CodeLoaded m
  doubleFits : (PointDouble.ARM64.wrapperRegion (doubleBase base)).Valid
  doubleChildFits : ∀ op, (PointDouble.ARM64.childRegion (doubleBase base) op).Valid
  addText : (PointAdd.ARM64.program (addBase base)).CodeLoaded m
  addChild : ∀ op, (PointAdd.ARM64.childImage (addBase base) op).CodeLoaded m
  addFits : (PointAdd.ARM64.wrapperRegion (addBase base)).Valid
  addChildFits : ∀ op, (PointAdd.ARM64.childRegion (addBase base) op).Valid
  coefficientFits : (PointAdd.ARM64.coefficientRegion (addBase base)).Valid
  coefficientLoaded : ∀ i : Fin 32, UInt8.ofBitVec (m.read8
    ((PointAdd.ARM64.coefficientRegion (addBase base)).base + BitVec.ofNat 64 i.val)) =
      PointAdd.ARM64.coefficientBytes[i.val]!
  coefficientRead : ∀ p, (PointAdd.ARM64.coefficientRegion (addBase base)).Contains p → m.canRead p 1 = true

structure BasePoint (base root : Word) (m : Arm64.Memory) : Prop where
  valid : (basePointRegion base).Valid
  disjoint : (localFrame root).Disjoint (basePointRegion base)
  read : ∀ p, (basePointRegion base).Contains p → m.canRead p 1 = true
  value : ∀ i : Fin 128, UInt8.ofBitVec (m.read8 ((basePointRegion base).base + BitVec.ofNat 64 i.val)) =
    PublicKey.basePointBytes[i.val]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
def admit (slot : Slot) (base root : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)) (sp : s.sp = root - 576#64)
    (live : s.status = .Running)
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (stack : HashStack root entry.mem)
    (text : ChildImages (base + 2272#64) root entry.mem)
    (point : BasePoint base root entry.mem) (linkAligned : (entry.readReg64 .lr).toNat % 4 = 0) :
    Invocation (base + 2272#64) := by
  have args := setup slot base s entry pc project
  have regs := regions slot base root s entry pc sp project
  have stackBase : entry.sp = root - 576#64 := args.2.1.trans sp
  let round : State := { entry with sp := entry.sp - 480#64 }
  have roundBase : round.sp = root - 1056#64 := by
    change entry.sp - 480#64 = _
    rw [stackBase, BitVec.sub_sub]
    rfl
  have stackNat : entry.sp.toNat = root.toNat - 576 := by
    rw [stackBase, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 576 ≤ root.toNat; have := stack.space; omega))]
    rfl
  have roundNat : round.sp.toNat = root.toNat - 1056 := by
    rw [roundBase, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1056 ≤ root.toNat; have := stack.space; omega))]
    rfl
  have geometry := stackRegion_valid root 1792 stack.space
  have scalarFit : 1216 + slot.scalar + 32 ≤ (localFrame root).bytes := by
    change 1216 + slot.scalar + 32 ≤ 1792
    cases slot <;> decide
  have outputFit : 1216 + 352 + 128 ≤ (localFrame root).bytes := by
    change 1216 + 352 + 128 ≤ 1792
    decide
  have inside {p : Word} (hit : (stackRegion entry).Contains p) : (localFrame root).Contains p :=
    regionSlice_inside _ _ _ geometry (by decide : 0 + 1216 ≤ 1792) p (regs.1 ▸ hit)
  have roundInside {p : Word} (hit : (roundStack round).Contains p) : (localFrame root).Contains p :=
    regionSlice_inside _ _ _ geometry (by decide : 0 + 1120 ≤ 1792) p (regs.2.1 ▸ hit)
  have outputInside {p : Word} (hit : (outputPoint entry).Contains p) : (localFrame root).Contains p :=
    regionSlice_inside _ _ _ geometry outputFit p (regs.2.2.2.2 ▸ hit)
  have scalarInside {p : Word} (hit : (inputScalar entry).Contains p) : (localFrame root).Contains p :=
    regionSlice_inside _ _ _ geometry scalarFit p (regs.2.2.2.1 ▸ hit)
  have baseBytes : pointAt entry (inputPoint entry).base = PublicKey.basePointBytes := by
    rw [regs.2.2.1]
    apply Vector.ext
    intro i hi
    simpa only [pointAt, Vector.getElem_ofFn] using point.value ⟨i, hi⟩
  have work : RoundWorkspace (base + 2272#64) round := by
    refine ⟨?_, ?_, ?_, text.align, fun p h => stack.readable p (roundInside h),
      fun p h => stack.writable p (roundInside h), fun p h => text.doubleSeparate p (roundInside h),
      fun p h => text.addSeparate p (roundInside h), ?_, text.doubleText, text.doubleChild,
      text.doubleFits, text.doubleChildFits, text.addText, text.addChild, text.addFits, text.addChildFits,
      text.coefficientFits, text.coefficientLoaded, text.coefficientRead⟩
    · rw [roundNat]; have := stack.space; omega
    · rw [roundNat]; have := stack.space; have := root.isLt; omega
    · apply beq_iff_eq.mpr
      change round.sp &&& 15#64 = 0#64
      rw [roundBase]
      exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 1056 (by have := stack.space; omega) (by decide) stack.aligned
    · exact fun p hit => text.coefficientSeparate p ⟨roundInside hit.1, hit.2⟩
  refine { cpu := entry, entry := args.1, running := args.2.2.1.trans live, wrapper := text.wrapper
           stackFits := ?_, stackAligned := ?_, stackRead := fun p hit => stack.readable p (inside hit)
           stackWrite := fun p hit => stack.writable p (inside hit)
           inputFits := regs.2.2.1.symm ▸ point.valid, inputRead := ?_, inputSeparate := ?_, inputValid := ?_
           scalarFits := regs.2.2.2.1.symm ▸ regionSlice_valid _ _ _ geometry scalarFit
           scalarRead := fun p hit => stack.readable p (scalarInside hit), scalarSeparate := ?_
           outputFits := regs.2.2.2.2.symm ▸ regionSlice_valid _ _ _ geometry outputFit
           outputWrite := fun p hit => stack.writable p (outputInside hit)
           outputSeparate := ?_, outputInput := ?_, outputScalar := ?_
           link := linkAligned, workspace := work, coefficientStack := ?_ }
  · rw [stackNat]; have := stack.space; omega
  · apply beq_iff_eq.mpr
    change entry.sp &&& 15#64 = 0#64
    rw [stackBase]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 576 (by have := stack.space; omega) (by decide) stack.aligned
  · rw [regs.2.2.1]; exact point.read
  · rw [regs.2.2.1]
    exact fun p hit => point.disjoint p ⟨inside hit.1, hit.2⟩
  · rw [baseBytes]; exact PublicKey.basePointBytes_formed
  · rw [regs.1, regs.2.2.2.1]
    exact regionSlices_disjoint _ 0 1216 (1216 + slot.scalar) 32 geometry (by omega) scalarFit
  · rw [regs.1, regs.2.2.2.2]
    exact regionSlices_disjoint _ 0 1216 (1216 + 352) 128 geometry (by decide) outputFit
  · rw [regs.2.2.1]
    exact fun p hit => point.disjoint p ⟨outputInside hit.1, hit.2⟩
  · rw [regs.2.2.2.1, regs.2.2.2.2]
    exact fun p hit => regionSlices_disjoint _ (1216 + slot.scalar) 32 (1216 + 352) 128 geometry
      (by cases slot <;> decide) outputFit p ⟨hit.2, hit.1⟩
  · exact fun p hit => text.coefficientSeparate p ⟨inside hit.1, hit.2⟩

open Crypto.Ed25519.PointMul.ARM64 (wrapperRegion wrapperCode)

structure LinkedFootprint (scope : BorrowScope) (child : Word) : Prop where
  root : ∀ p, (wrapperRegion child).Contains p → scope.protected p
  double : ∀ p, doubleCode child p → scope.protected p
  add : ∀ p, addCode child p → scope.protected p
  coefficient : ∀ p, (PointAdd.ARM64.coefficientRegion (addBase child)).Contains p → scope.protected p

private theorem codeFromCells {prog : Program} {region : Region} {a b : Arm64.Memory}
    (eq : prog.base = region.base ∧ prog.code.length = region.bytes) (valid : region.Valid)
    (before : prog.CodeLoaded a) (same : ∀ p, region.Contains p → b.cells p = a.cells p) : prog.CodeLoaded b := by
  apply codeLoaded_of_cells before
  intro i fits
  rw [eq.1]
  exact same _ (caller_region_contains_offset region valid i (eq.2 ▸ fits))

set_option maxRecDepth 14000 in
theorem ChildImages.transfer {child root : Word} {a b : Arm64.Memory} {scope : BorrowScope}
    (text : ChildImages child root a) (s : LinkedFootprint scope child)
    (same : SameCellsOn scope.protected a b) : ChildImages child root b := by
  have wrapperValid : (wrapperRegion child).Valid := by
    have h := (codeLoaded_iff.mp text.wrapper).2.1
    rw [(wrapperCode child).1, (wrapperCode child).2] at h
    exact h
  refine ⟨codeFromCells (wrapperCode child) wrapperValid text.wrapper
    (fun p hit => (same p (s.root p hit)).symm), text.align, text.doubleSeparate, text.addSeparate,
    text.coefficientSeparate, ?_, ?_, text.doubleFits, text.doubleChildFits, ?_, ?_, text.addFits,
    text.addChildFits, text.coefficientFits, ?_, ?_⟩
  · exact codeFromCells (PointDouble.ARM64.wrapperCode _) text.doubleFits text.doubleText
      (fun p hit => (same p (s.double p (.inl hit))).symm)
  · intro op
    exact codeFromCells (PointDouble.ARM64.childrenCode _ op) (text.doubleChildFits op) (text.doubleChild op)
      (fun p hit => (same p (s.double p (.inr ⟨op, hit⟩))).symm)
  · exact codeFromCells (PointAdd.ARM64.wrapperCode _) text.addFits text.addText
      (fun p hit => (same p (s.add p (.inl hit))).symm)
  · intro op
    exact codeFromCells (PointAdd.ARM64.childrenCode _ op) (text.addChildFits op) (text.addChild op)
      (fun p hit => (same p (s.add p (.inr ⟨op, hit⟩))).symm)
  · intro i
    have inside := caller_region_contains_offset _ text.coefficientFits i.val i.isLt
    rw [read8_of_cell _ (same _ (s.coefficient _ inside)).symm]
    exact text.coefficientLoaded i
  · intro p hit
    exact (Crypto.SHA512OneShot.read_one_of_cell (same _ (s.coefficient _ hit)).symm).trans
      (text.coefficientRead p hit)

theorem BasePoint.transfer {base root : Word} {a b : Arm64.Memory}
    (point : BasePoint base root a)
    (same : ∀ p, (basePointRegion base).Contains p → b.cells p = a.cells p) :
    BasePoint base root b := by
  refine ⟨point.valid, point.disjoint, ?_, ?_⟩
  · intro p hit
    exact (Crypto.SHA512OneShot.read_one_of_cell (same p hit)).trans (point.read p hit)
  · intro i
    have inside := caller_region_contains_offset _ point.valid i.val i.isLt
    rw [read8_of_cell _ (same _ inside)]
    exact point.value i

theorem returnAddress (slot : Slot) (base : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (projection : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite slot.stage + 4) := by
  let ready := runDecoded (stageSetup slot.stage) s
  have branch := Crypto.Ed25519.PublicKey.ARM64.linkedBranch_effect ready (callDelta slot.stage)
  have actual := congrArg (fun t : State => t.readReg64 .lr) projection
  simp only [projection_read64] at actual
  rw [actual]
  change (Crypto.Ed25519.PublicKey.ARM64.linkedBranch ready (callDelta slot.stage)).readReg64 .lr = _
  have atCall : ready.pc = s.pc + BitVec.ofNat 64 (4 * (stageSetup slot.stage).length) :=
    (stage_arguments slot.stage s).2.2.2
  rw [branch.link, atCall, pc, stageSite]
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

#print axioms setup
#print axioms regions
#print axioms admit
#print axioms ChildImages.transfer
#print axioms returnAddress

end Crypto.Ed25519.Sign.ARM64.Multiply
