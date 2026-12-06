import Proofs.Ed25519PublicKey.ARM64PointSlotGeometry
import Proofs.Ed25519PublicKey.ARM64PointMulExecution

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.ARM64 (run_append enter_caller reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)

def snapshotPrefix (s : Arm64.State) (source : Arm64.Reg) (offset : Nat) : Nat → Arm64.State
  | 0 => s
  | i + 1 => runDecoded (snapshotCoordinate source (32 * i) (offset + 32 * i))
      (snapshotPrefix s source offset i)

structure SnapshotSequenceGrant (s : Arm64.State) (source : Arm64.Reg) (offset : Nat) : Prop where
  each : ∀ i : Fin 4, CoordinateSnapshotGrant (snapshotPrefix s source offset i.val) source
    (32 * i.val) (offset + 32 * i.val)

theorem snapshotPrefix_code (s : Arm64.State) (source : Arm64.Reg) (offset n : Nat) :
    snapshotPrefix s source offset n =
      runDecoded ((List.range n).flatMap (fun i => snapshotCoordinate source (32 * i) (offset + 32 * i))) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snapshotPrefix, ih, List.range_succ, List.flatMap_append, run_append]
    simp

theorem snapshotPrefix_geometry (s : Arm64.State) (source : Arm64.Reg) (offset : Nat)
    (reg : source = .x1 ∨ source = .x2) (grant : SnapshotSequenceGrant s source offset)
    (n : Nat) (bound : n ≤ 4) :
    let out := snapshotPrefix s source offset n
    out.sp = s.sp ∧ out.readReg64 .x15 = s.readReg64 .x15 ∧ out.readReg64 .x19 = s.readReg64 .x19 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have past := ih (by omega)
    have step := snapshotCoordinate_effect (snapshotPrefix s source offset n) source (32 * n) (offset + 32 * n)
      reg (grant.each i)
    exact ⟨step.stack.trans past.1, step.localBase.trans past.2.1, step.target.trans past.2.2⟩

theorem snapshotPrefix_scalar (s : Arm64.State) (source : Arm64.Reg) (offset : Nat)
    (reg : source = .x1 ∨ source = .x2) (grant : SnapshotSequenceGrant s source offset)
    (n : Nat) (bound : n ≤ 4) :
    (snapshotPrefix s source offset n).readReg64 .x20 = s.readReg64 .x20 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have step := snapshotCoordinate_effect (snapshotPrefix s source offset n) source (32 * n) (offset + 32 * n)
      reg (grant.each i)
    exact step.scalar.trans (ih (by omega))

private theorem copiedCoordinate_outside (s : Arm64.State) (source target p : BitVec 64)
    (apart : 32 ≤ (p - target).toNat) : (copiedCoordinate s source target).cells p = s.mem.cells p := by
  have shape : copiedCoordinate s source target =
      writeWords s.mem target (fun i => s.mem.read64 (source + BitVec.ofNat 64 (8 * i))) 4 := by
    simp [copiedCoordinate, writeWords]
  rw [shape]
  exact writeWords_outside _ _ _ 4 _ apart

theorem snapshotPrefix_outside (s : Arm64.State) (source : Arm64.Reg) (offset : Nat)
    (reg : source = .x1 ∨ source = .x2) (grant : SnapshotSequenceGrant s source offset)
    (p : BitVec 64) (n : Nat) (bound : n ≤ 4)
    (apart : ∀ i < n, 32 ≤ (p - snapshotDst s (offset + 32 * i)).toNat) :
    (snapshotPrefix s source offset n).mem.cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    let mid := snapshotPrefix s source offset n
    have prior := ih (by omega) (fun j hj => apart j (by omega))
    have ptr := (snapshotPrefix_geometry s source offset reg grant n (by omega)).2.1
    have effect := snapshotCoordinate_effect mid source (32 * n) (offset + 32 * n) reg (grant.each i)
    have dst : snapshotDst mid (offset + 32 * n) = snapshotDst s (offset + 32 * n) := by
      unfold snapshotDst
      rw [ptr]
    rw [show (snapshotPrefix s source offset (n + 1)).mem = _ from effect.memory]
    rw [copiedCoordinate_outside mid _ _ p (by rw [dst]; exact apart n (by omega))]
    exact prior

structure SnapshotFrameGrant (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

private theorem pointSave_stack (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (pointSaved op s).sp = s.sp - 96#64 - (coreLocals op).zeroExtend 64 ∧
      (pointSaved op s).readReg64 .x0 = s.readReg64 .x0 := by
  unfold pointSaved pointSaveCode
  rw [enter_caller s (coreLocals op) frame.aligned frame.frameAligned frame.write]
  simp (config := {decide := true}) [enteredState, reserveLocals, Arm64.State.readReg64,
    Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem capture_geometry (s : Arm64.State) :
    let out := runDecoded captureSetup s
    out.sp = s.sp ∧ out.readReg64 .x15 = s.sp ∧ out.readReg64 .x19 = s.readReg64 .x0 := by
  simp (config := {decide := true}) [captureSetup, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem capture_sp (s : Arm64.State) :
    (runDecoded captureSetup s).sp = (runDecoded captureSetup s).readReg64 .x15 :=
  (capture_geometry s).1.trans (capture_geometry s).2.1.symm

theorem pointOperands_geometry (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128) :
    (pointOperands op s).sp = s.sp - 96#64 - (coreLocals op).zeroExtend 64 ∧
      (pointOperands op s).readReg64 .x19 = s.readReg64 .x0 := by
  have saved := pointSave_stack op s frame
  have captured := capture_geometry (pointSaved op s)
  have leftLoop := snapshotPrefix_geometry (pointTarget op s) .x1 0 (.inl rfl) left 4 (by decide)
  have leftShape : snapshotPrefix (pointTarget op s) .x1 0 4 = pointLeft op s :=
    snapshotPrefix_code _ _ _ _
  rw [leftShape] at leftLoop
  have stack := leftLoop.1.trans (captured.1.trans saved.1)
  have destination := leftLoop.2.2.trans (captured.2.2.trans saved.2)
  cases op with
  | doubling => exact ⟨stack, destination⟩
  | addition =>
    have rightLoop := snapshotPrefix_geometry (pointLeft .addition s) .x2 128 (.inr rfl) (right rfl) 4 (by decide)
    have rightShape : snapshotPrefix (pointLeft .addition s) .x2 128 4 = pointOperands .addition s :=
      snapshotPrefix_code _ _ _ _
    rw [rightShape] at rightLoop
    exact ⟨rightLoop.1.trans stack, rightLoop.2.2.trans destination⟩

private theorem snapshotSaveGap (op : PointOperation) :
    ∀ (part : Fin 2) (i : Fin 4) (j : Fin 96),
      32 ≤ (((coreLocals op).zeroExtend 64 + BitVec.ofNat 64 j.val) -
        (BitVec.ofNat 12 (128 * part.val + 32 * i.val)).zeroExtend 64).toNat := by
  cases op <;> decide +kernel


private theorem capture_memory (s : Arm64.State) : (runDecoded captureSetup s).mem = s.mem := rfl

set_option maxRecDepth 8192 in
private theorem snapshot_from_frame (op : PointOperation) (s t : Arm64.State)
    (source : Arm64.Reg) (reg : source = .x1 ∨ source = .x2)
    (part : Fin 2) (grant : SnapshotSequenceGrant t source (128 * part.val))
    (localPtr : t.readReg64 .x15 = s.sp - 96#64 - (coreLocals op).zeroExtend 64)
    (j : Fin 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
    (snapshotPrefix t source (128 * part.val) 4).mem.cells p = t.mem.cells p := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
  let localBase := s.sp - 96#64 - (coreLocals op).zeroExtend 64
  have address : p = localBase + ((coreLocals op).zeroExtend 64 + BitVec.ofNat 64 j.val) := by
    dsimp only [p, localBase]
    rw [← BitVec.add_assoc, BitVec.sub_add_cancel]
  apply snapshotPrefix_outside t source (128 * part.val) reg grant p 4 (by decide)
  intro i hi
  rw [snapshotDst, localPtr, address, shifted_delta]
  exact snapshotSaveGap op part ⟨i, hi⟩ j

theorem pointTarget_stack (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (pointTarget op s).readReg64 .x15 = s.sp - 96#64 - (coreLocals op).zeroExtend 64 :=
  (capture_geometry (pointSaved op s)).2.1.trans (pointSave_stack op s frame).1

private theorem pointSave_mem (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (pointSaved op s).mem = frameMem s 96#64 := by
  unfold pointSaved pointSaveCode
  rw [enter_caller s (coreLocals op) frame.aligned frame.frameAligned frame.write]
  rfl

theorem pointTarget_memory (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (pointTarget op s).mem = frameMem s 96#64 :=
  (capture_memory (pointSaved op s)).trans (pointSave_mem op s frame)

theorem pointTarget_argument (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (r : Arm64.Reg) (argument : r = .x1 ∨ r = .x2) :
    (pointTarget op s).readReg64 r = s.readReg64 r := by
  unfold pointTarget pointSaved pointSaveCode
  rw [enter_caller s (coreLocals op) frame.aligned frame.frameAligned frame.write]
  rcases argument with rfl | rfl <;>
    simp (config := {decide := true}) [captureSetup, enteredState, reserveLocals, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub,
      addWithCarry64_add, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem pointLeft_savedByte (op : PointOperation) (s : Arm64.State)
    (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0) (j : Fin 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
    (pointLeft op s).mem.cells p = (frameMem s 96#64).cells p := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
  have shape : snapshotPrefix (pointTarget op s) .x1 0 4 = pointLeft op s :=
    snapshotPrefix_code _ _ _ _
  have cells : (snapshotPrefix (pointTarget op s) .x1 0 4).mem.cells p = (pointTarget op s).mem.cells p :=
    snapshot_from_frame op s (pointTarget op s) .x1 (.inl rfl) ⟨0, by decide⟩ left (pointTarget_stack op s frame) j
  change (pointLeft op s).mem.cells p = _
  rw [← shape, cells, show (pointTarget op s).mem = _ from capture_memory (pointSaved op s), pointSave_mem op s frame]

set_option maxRecDepth 8192 in
private theorem additionRight_savedByte (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget .addition s) .x1 0)
    (right : SnapshotSequenceGrant (pointLeft .addition s) .x2 128) (j : Fin 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
    (pointOperands .addition s).mem.cells p = (pointLeft .addition s).mem.cells p := by
  have geometry := snapshotPrefix_geometry (pointTarget .addition s) .x1 0 (.inl rfl) left 4 (by decide)
  have leftCode : snapshotPrefix (pointTarget .addition s) .x1 0 4 = pointLeft .addition s :=
    snapshotPrefix_code _ _ _ _
  have rightPtr : (pointLeft .addition s).readReg64 .x15 =
      s.sp - 96#64 - (coreLocals .addition).zeroExtend 64 := by
    rw [← leftCode]
    exact geometry.2.1.trans (pointTarget_stack .addition s frame)
  have cells := snapshot_from_frame .addition s (pointLeft .addition s) .x2 (.inr rfl)
    ⟨1, by decide⟩ right rightPtr j
  have rightCode : snapshotPrefix (pointLeft .addition s) .x2 128 4 = pointOperands .addition s :=
    snapshotPrefix_code _ _ _ _
  rw [show 128 * (⟨1, by decide⟩ : Fin 2).val = 128 from rfl, rightCode] at cells
  exact cells

set_option maxRecDepth 8192 in
theorem pointOperands_savedByte (op : PointOperation) (s : Arm64.State)
    (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (j : Fin 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
    (pointOperands op s).mem.cells p = (frameMem s 96#64).cells p := by
  cases op with
  | doubling => exact pointLeft_savedByte .doubling s frame left j
  | addition =>
    exact (additionRight_savedByte s frame left (right rfl) j).trans (pointLeft_savedByte .addition s frame left j)

theorem pointLeft_localBase (op : PointOperation) (s : Arm64.State)
    (frame : SnapshotFrameGrant s) (left : SnapshotSequenceGrant (pointTarget op s) .x1 0) :
    (pointLeft op s).readReg64 .x15 = s.sp - 96#64 - (coreLocals op).zeroExtend 64 := by
  have geometry := snapshotPrefix_geometry (pointTarget op s) .x1 0 (.inl rfl) left 4 (by decide)
  have code : snapshotPrefix (pointTarget op s) .x1 0 4 = pointLeft op s := snapshotPrefix_code _ _ _ _
  rw [← code]
  exact geometry.2.1.trans (pointTarget_stack op s frame)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointOperands_outside (op : PointOperation) (s : Arm64.State) (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (p : BitVec 64) (savedGap : 96 ≤ (p - (s.sp - 96#64)).toNat)
    (leftGap : ∀ i < 4, 32 ≤ (p - snapshotDst (pointTarget op s) (32 * i)).toNat)
    (rightGap : ∀ i < 4, 32 ≤ (p - snapshotDst (pointLeft op s) (128 + 32 * i)).toNat) :
    (pointOperands op s).mem.cells p = s.mem.cells p := by
  have leftCode : snapshotPrefix (pointTarget op s) .x1 0 4 = pointLeft op s := snapshotPrefix_code _ _ _ _
  have copied := snapshotPrefix_outside (pointTarget op s) .x1 0 (.inl rfl) left p 4 (by decide)
    (fun i hi => by simpa only [Nat.zero_add] using leftGap i hi)
  rw [leftCode] at copied
  have leftKept : (pointLeft op s).mem.cells p = s.mem.cells p := by
    rw [copied, show (pointTarget op s).mem = _ from capture_memory (pointSaved op s), pointSave_mem op s frame]
    exact writeWords_outside _ _ _ 12 _ savedGap
  cases op with
  | doubling => exact leftKept
  | addition =>
    have rightCode : snapshotPrefix (pointLeft .addition s) .x2 128 4 = pointOperands .addition s :=
      snapshotPrefix_code _ _ _ _
    have rightKept := snapshotPrefix_outside (pointLeft .addition s) .x2 128 (.inr rfl) (right rfl)
      p 4 (by decide) rightGap
    rw [rightCode] at rightKept
    exact rightKept.trans leftKept

def parentResultOffset : PointOperation → BitVec 64
  | .addition => 128#64
  | .doubling => 0#64

private theorem operandDestination_offset (op : PointOperation) (sp : BitVec 64) :
    sp + parentResultOffset op =
      sp - 96#64 - (coreLocals op).zeroExtend 64 + pointResultOffset op := by
  rw [BitVec.sub_sub]
  cases op with
  | addition =>
    change sp + 128#64 = sp - 672#64 + 800#64
    rw [show 800#64 = 672#64 + 128#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  | doubling =>
    change sp + 0#64 = sp - 480#64 + 480#64
    rw [BitVec.sub_add_cancel, BitVec.add_zero]

attribute [local irreducible] pointOperands

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointOperands_destinationOffset (op : PointOperation) (s : Arm64.State)
    (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (destination : s.readReg64 .x0 = s.sp + parentResultOffset op) :
    (pointOperands op s).readReg64 .x19 = (pointOperands op s).sp + pointResultOffset op := by
  have geometry := pointOperands_geometry op s frame left right
  exact geometry.2.trans (destination.trans
    ((operandDestination_offset op s.sp).trans (congrArg (· + pointResultOffset op) geometry.1.symm)))

theorem pointOperands_slotGeometry (op : PointOperation) (s : Arm64.State)
    (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (destination : s.readReg64 .x0 = s.sp + parentResultOffset op) :
    PointSlots op (pointOperands op s) :=
  pointSlots_of_destination op _ (pointOperands_destinationOffset op s frame left right destination)

end Crypto.Ed25519.PublicKey.ARM64
