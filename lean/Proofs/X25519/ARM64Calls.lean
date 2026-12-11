import Models.X25519LadderImage
import Proofs.X25519.LadderSchedule
import Proofs.X25519Invert.ARM64Call

namespace Crypto.X25519.Ladder.ARM64

open Crypto.Poly1305.ARM64 (Replay decodeAt routineImage call_state checkStraightLine fragment_replay)
open Crypto.X25519.Mul.Standard.ARM64 (mov)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

abbrev image := routineImage instructions

inductive CallPlan
  | swap (left right : Slot)
  | work (job : Work)
  | inverse (dest input : Slot)

def CallPlan.routine : CallPlan → Routine
  | .swap .. => .cswap
  | .inverse .. => .invert
  | .work (.add ..) => .add
  | .work (.sub ..) => .sub
  | .work (.mul ..) => .mul
  | .work (.scale ..) => .mulA24

def loadSlot (register : Arm64.Reg) (slot : Slot) : Arm64.Instr :=
  .addSubImm .W64 .ADD register .sp (BitVec.ofNat 12 slot.offset) false

def CallPlan.prepare : CallPlan → List Arm64.Instr
  | .swap left right => [loadSlot .x0 left, loadSlot .x1 right, mov .x2 .x19]
  | .work (.add dest left right) | .work (.sub dest left right) | .work (.mul dest left right) =>
      [loadSlot .x0 left, loadSlot .x1 right, loadSlot .x2 dest]
  | .inverse dest input => [loadSlot .x0 input, loadSlot .x1 dest]
  | .work (.scale dest input) => [loadSlot .x1 dest, loadSlot .x0 input]

def CallPlan.displacement (offset : Nat) (plan : CallPlan) : BitVec 64 :=
  BitVec.ofNat 64 (routineOffset plan.routine) - BitVec.ofNat 64 offset

def CallPlan.code (offset : Nat) (plan : CallPlan) : List Arm64.Instr :=
  plan.prepare ++ [.bl (plan.displacement offset)]

def swapPlans : List CallPlan := [.swap .x2 .x3, .swap .z2 .z3]

def plans : List CallPlan :=
  swapPlans ++ workSchedule.map CallPlan.work ++ swapPlans ++
    [.inverse .temp .z2, .work (.mul .d .x2 .temp)]

theorem plan_length : plans.length = 24 := by decide +kernel

theorem site_length : callSites.length = 24 := by decide +kernel

def planAt (i : Fin 24) : CallPlan := plans[i.val]'(by simpa only [plan_length] using i.isLt)

def siteAt (i : Fin 24) : Nat := (callSites[i.val]'(by simpa only [site_length] using i.isLt)).1

def decodeCall (i : Fin 24) : Option (List Arm64.Instr) :=
  let plan := planAt i
  ((instructions.drop (siteAt i / 4 - plan.prepare.length)).take (plan.prepare.length + 1)).mapM
    Crypto.Keccak256.ARM64.decodeChunk

set_option maxRecDepth 8192 in
theorem exact_calls (i : Fin 24) : decodeCall i = some ((planAt i).code (siteAt i)) := by
  have checked : ∀ i : Fin 24, decodeCall i = some ((planAt i).code (siteAt i)) := by decide +kernel
  exact checked i

set_option maxRecDepth 8192 in
theorem call_opcode (i : Fin 24) :
    decodeAt image (siteAt i) = some (.bl ((planAt i).displacement (siteAt i))) := by
  have checked : ∀ i : Fin 24, decodeAt image (siteAt i) =
      some (.bl ((planAt i).displacement (siteAt i))) := by decide +kernel
  exact checked i

def prepareOffset (i : Fin 24) : Nat := siteAt i - 4 * (planAt i).prepare.length

set_option maxRecDepth 8192 in
theorem prepare_checked (i : Fin 24) :
    checkStraightLine image (prepareOffset i) (planAt i).prepare = true := by
  have checked : ∀ i : Fin 24,
      checkStraightLine image (prepareOffset i) (planAt i).prepare = true := by decide +kernel
  exact checked i

def CallPlan.arguments (plan : CallPlan) (before after : Arm64.State) : Prop :=
  let address (slot : Slot) := before.sp + BitVec.ofNat 64 slot.offset
  let two dest left :=
    after.readReg64 .x0 = address dest ∧ after.readReg64 .x1 = address left
  match plan with
  | .swap left right => two left right ∧ after.readReg64 .x2 = before.readReg64 .x19
  | .work (.add dest left right) | .work (.sub dest left right) | .work (.mul dest left right) =>
      two left right ∧ after.readReg64 .x2 = address dest
  | .inverse dest input | .work (.scale dest input) => two input dest

private theorem slot_width (slot : Slot) :
    (BitVec.ofNat 12 slot.offset).setWidth 64 = BitVec.ofNat 64 slot.offset := by
  cases slot <;> decide +kernel

set_option maxRecDepth 8192 in
theorem CallPlan.prepare_effect (plan : CallPlan) (s : Arm64.State) :
    let out := runDecoded plan.prepare s
    plan.arguments s out ∧ out.sp = s.sp ∧ out.mem = s.mem ∧ out.status = s.status ∧
      out.pc = s.pc + BitVec.ofNat 64 (4 * plan.prepare.length) := by
  cases plan <;> (try cases ‹Work›) <;>
    simp (config := {decide := true}) [CallPlan.prepare, CallPlan.arguments, loadSlot,
      runDecoded, mov, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19,
      Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, slot_width]

theorem prepared_replay (i : Fin 24) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 (prepareOffset i))
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    let prepared := runDecoded (planAt i).prepare s
    ∃ events, Replay (image base) s (planAt i).prepare events prepared ∧
      (planAt i).arguments s prepared ∧ prepared.pc = base + BitVec.ofNat 64 (siteAt i) := by
  let plan := planAt i
  obtain ⟨arguments, _, _, status, next⟩ := plan.prepare_effect s
  obtain ⟨events, replay⟩ := fragment_replay (prepare_checked i) pc loaded (status.trans live)
  refine ⟨events, replay, arguments, ?_⟩
  have relative : BitVec.ofNat 64 (prepareOffset i) + BitVec.ofNat 64 (4 * plan.prepare.length) =
      BitVec.ofNat 64 (siteAt i) := by
    have checked : ∀ i : Fin 24, BitVec.ofNat 64 (prepareOffset i) +
        BitVec.ofNat 64 (4 * (planAt i).prepare.length) = BitVec.ofNat 64 (siteAt i) := by decide +kernel
    exact checked i
  rw [next, pc, BitVec.add_assoc, relative]

theorem call_target {i : Fin 24} {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 (siteAt i)) :
    (execute (.bl ((planAt i).displacement (siteAt i))) s).pc =
      base + BitVec.ofNat 64 (routineOffset (planAt i).routine) := by
  rw [call_state]
  change s.pc + (planAt i).displacement (siteAt i) = _
  rw [pc, BitVec.add_assoc, CallPlan.displacement]
  let offset := BitVec.ofNat 64 (siteAt i)
  let target := BitVec.ofNat 64 (routineOffset (planAt i).routine)
  have adjust : offset + (target - offset) = target :=
    calc
      _ = target + offset - offset := by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
        ac_rfl
      _ = target := BitVec.add_sub_cancel target offset
  rw [adjust]

def callInstr (i : Fin 24) : Arm64.Instr := .bl ((planAt i).displacement (siteAt i))

def callee (i : Fin 24) (s : Arm64.State) : Arm64.State := execute (callInstr i) s

theorem callee_registers (i : Fin 24) (s : Arm64.State) :
    let entered := callee i s
    entered.readReg64 .lr = s.pc + 4 ∧
      entered.readReg64 .x0 = s.readReg64 .x0 ∧
      entered.readReg64 .x1 = s.readReg64 .x1 ∧
      entered.readReg64 .x2 = s.readReg64 .x2 ∧
      entered.sp = s.sp ∧ entered.mem = s.mem ∧ entered.status = s.status := by
  simp (config := {decide := true}) [callee, callInstr, call_state, Arm64.State.setPC,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.lr]

theorem call_replay (i : Fin 24) {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 (siteAt i))
    (loaded : (image base).CodeLoaded s.mem) (running : s.status = .Running) :
    Replay (image base) s [callInstr i] [instructionObservation (callInstr i) s] (callee i s) := by
  have bound : siteAt i < 2 ^ 64 := by
    have checked : ∀ i : Fin 24, siteAt i < 2 ^ 64 := by decide +kernel
    exact checked i
  have rel : (s.pc - base).toNat = siteAt i := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have opcode : (image base).fetch s.pc = some (callInstr i) := by
    change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [rel]
    exact call_opcode i
  have same := (callee_registers i s).2.2.2.2.2.2
  exact .step running opcode (loaded_fetch_of_fetch loaded opcode) (.nil _ (same.trans running))

end Crypto.X25519.Ladder.ARM64
