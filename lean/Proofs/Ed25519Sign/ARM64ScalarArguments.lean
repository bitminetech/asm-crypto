import Proofs.Ed25519Sign.ARM64HashMemory

namespace Crypto.Ed25519.Sign.ARM64.Scalar

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice stackRegion_valid regionSlice_valid
  regionSlice_inside regionSlices_disjoint)

/-- The signed scalar is assembled from two Montgomery products and an addition. -/
inductive Slot
  | multiply
  | unscale
  | add

def Slot.stage : Slot → Stage
  | .multiply => .challengeMultiply
  | .unscale => .unscale
  | .add => .scalarAdd

def Slot.leftOffset : Slot → Nat
  | .multiply => 0
  | .unscale => 320
  | .add => 256

def Slot.rightAddress (slot : Slot) (base sp : Word) : Word :=
  match slot with
  | .multiply => sp + 288#64
  | .unscale => base + 5912#64 + 72#64
  | .add => sp + 128#64

def Slot.resultAddress (slot : Slot) (sp signature : Word) : Word :=
  match slot with
  | .multiply => sp + 320#64
  | .unscale => sp + 128#64
  | .add => signature + 32#64

def Slot.childBase (slot : Slot) (base : Word) : Word :=
  match slot with
  | .multiply | .unscale => base + 1280#64
  | .add => base + 2176#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
theorem setup (slot : Slot) (base signature : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (modulus : s.readReg64 .x21 = base + 5912#64) (destination : s.readReg64 .x20 = signature)
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    entry.pc = slot.childBase base ∧ entry.sp = s.sp ∧ entry.status = s.status ∧
    entry.readReg64 .x0 = s.sp + BitVec.ofNat 64 slot.leftOffset ∧
    entry.readReg64 .x1 = slot.rightAddress base s.sp ∧
    entry.readReg64 .x2 = base + 5912#64 ∧
    entry.readReg64 .x3 = slot.resultAddress s.sp signature ∧
    entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite slot.stage + 4) := by
  change s.regs.regs 21#5 = _ at modulus
  change s.regs.regs 20#5 = _ at destination
  have pcEq := congrArg State.pc project
  have spEq := congrArg State.sp project
  have statusEq := congrArg State.status project
  have reg (r : Reg) : entry.readReg64 r = (childEntry slot.stage s).readReg64 r := by
    simpa only [projection_read64] using congrArg (fun st : State => st.readReg64 r) project
  have lhs := reg .x0
  have rhs := reg .x1
  have modEq := reg .x2
  have result := reg .x3
  have link := reg .lr
  simp only [projection_pc, projection_sp, projection_status] at pcEq spEq statusEq
  cases slot <;>
    simp only [Slot.stage, Slot.leftOffset, Slot.rightAddress, Slot.resultAddress, Slot.childBase,
      stageStart, stageSite] at pc pcEq spEq statusEq lhs rhs modEq result link ⊢ <;>
    simp (config := {decide := true}) [childEntry, callDelta, stageSite, stageSetup, stageStart,
      stageTarget, runDecoded, Crypto.Ed25519.PublicKey.ARM64.linkedBranch,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, evalAddSub,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, addWithCarry64_add, pc, BitVec.add_assoc,
      Crypto.Ed25519.Sign.ARM64.add, Crypto.Ed25519.Sign.ARM64.copy, destination, modulus] at pcEq spEq statusEq lhs rhs modEq result link ⊢ <;>
    exact ⟨pcEq, spEq, statusEq, lhs, rhs, modEq, result, link⟩

def leftArea (slot : Slot) (root : Word) : Region :=
  regionSlice (localFrame root) (1216 + slot.leftOffset) 32

def modulusArea (base : Word) : Region := ⟨base + 5912#64, 136⟩

def rightArea (slot : Slot) (base root : Word) : Region :=
  match slot with
  | .multiply => regionSlice (localFrame root) (1216 + 288) 32
  | .unscale => regionSlice (modulusArea base) 72 32
  | .add => regionSlice (localFrame root) (1216 + 128) 32

def resultArea (slot : Slot) (root signature : Word) : Region :=
  match slot with
  | .multiply => regionSlice (localFrame root) (1216 + 320) 32
  | .unscale => regionSlice (localFrame root) (1216 + 128) 32
  | .add => regionSlice ⟨signature, 64⟩ 32 32

private theorem slotBase {root sp : Word} (spEq : sp = root - 576#64) (off : Nat) :
    (regionSlice (localFrame root) (1216 + off) 32).base = sp + BitVec.ofNat 64 off := by
  have bottom : (regionSlice (localFrame root) 1216 576).base = sp := by
    rw [localFrame, stackRegion_slice _ _ _ _ (by decide), spEq]
  rw [← bottom]
  simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]

theorem regions (slot : Slot) (base root signature : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (sp : s.sp = root - 576#64) (modulus : s.readReg64 .x21 = base + 5912#64)
    (destination : s.readReg64 .x20 = signature)
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    (⟨entry.readReg64 .x0, 32⟩ : Region) = leftArea slot root ∧
    (⟨entry.readReg64 .x1, 32⟩ : Region) = rightArea slot base root ∧
    (⟨entry.readReg64 .x2, 136⟩ : Region) = modulusArea base ∧
    (⟨entry.readReg64 .x3, 32⟩ : Region) = resultArea slot root signature := by
  obtain ⟨_, _, _, left, right, mod, result, _⟩ := setup slot base signature s entry pc modulus destination project
  refine ⟨?_, ?_, by rw [mod]; rfl, ?_⟩
  · rw [left, ← slotBase sp]
    rfl
  · rw [right]
    cases slot <;> simp only [Slot.rightAddress, rightArea]
    · rw [← slotBase sp 288]
      rfl
    · rfl
    · rw [← slotBase sp 128]
      rfl
  · rw [result]
    cases slot <;> simp only [Slot.resultAddress, resultArea]
    · rw [← slotBase sp 320]
      rfl
    · rw [← slotBase sp 128]
      rfl
    · rfl

#print axioms setup
#print axioms regions

end Crypto.Ed25519.Sign.ARM64.Scalar
