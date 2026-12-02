import Proofs.AES128CTR.ARM64SboxCore
import Proofs.AES128CTR.ARM64SboxNativeLoop

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def sboxStepCheck (off : Nat) (step : SboxStep) : Bool :=
  match step with
  | .multiply site => decide (off = multiplySites.get site - 40)
  | _ =>
    let ops := sboxStepCode step
    decide (off % 4 = 0 ∧ off + 4 * ops.length < 2 ^ 64) &&
      checkStraightLine (routineSlice sboxInstructions off ops.length) 0 ops

def sboxPlanCheck : Nat → List SboxStep → Bool
  | _, [] => true
  | off, step :: rest =>
    sboxStepCheck off step && sboxPlanCheck (off + 4 * (sboxStepCode step).length) rest

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem sbox_plan_checked : sboxPlanCheck 0x1c sboxSteps = true := by
  decide +kernel

theorem sbox_local_checked {off : Nat} {ops : List Arm64.Instr}
    (valid : (decide (off % 4 = 0 ∧ off + 4 * ops.length < 2 ^ 64) &&
      checkStraightLine (routineSlice sboxInstructions off ops.length) 0 ops) = true) :
    checkStraightLine (routineImage sboxInstructions) off ops = true := by
  simp only [Bool.and_eq_true] at valid
  obtain ⟨bounds, sliced⟩ := valid
  obtain ⟨align, size⟩ := of_decide_eq_true bounds
  exact sbox_checked_slice align size sliced

attribute [local irreducible] runDecoded multiplyStack

def sboxOperationEvents (op : SboxStep) (s : Arm64.State) : List InstructionObservation :=
  match op with
  | .multiply site => multiplyStackEvents site s
  | _ => decodedEvents (sboxStepCode op) s

theorem sbox_operation_native (base : BitVec 64) (s : Arm64.State) (op : SboxStep) (off : Nat)
    (checked : sboxStepCheck off op = true) (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 off)
    (scratch : SboxScratch s) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (sboxOperationEvents op s) (runSboxStep op s) := by
  have done := (sbox_step_effect op s scratch).2.2.2.1.trans live
  cases op with
  | multiply site =>
    have offset : off = multiplySites.get site - 40 := of_decide_eq_true checked
    have reads (i : Fin 8) : s.mem.canRead ((s.sp + BitVec.ofNat 64 (multiplyDisplacements.get site)) +
        (BitVec.ofNat 64 i.val <<< (3 : Nat))) 8 = true := by
      rw [multiply_slot_address]
      exact scratch.read (multiplySlot site) i
    exact multiply_stack_replay base s site (by rwa [offset] at pc) live loaded reads
  | square =>
    exact native_observed_fragment (routine := .sbox) (sbox_local_checked checked) pc loaded done
  | copyResult =>
    exact native_observed_fragment (routine := .sbox) (sbox_local_checked checked) pc loaded done
  | save slot =>
    exact native_observed_fragment (routine := .sbox) (sbox_local_checked checked) pc loaded done
  | affine =>
    exact native_observed_fragment (routine := .sbox) (sbox_local_checked checked) pc loaded done

def sboxStepsEvents : List SboxStep → Arm64.State → List InstructionObservation
  | [], _ => []
  | op :: tail, s => sboxOperationEvents op s ++ sboxStepsEvents tail (runSboxStep op s)

theorem sbox_steps_native (base : BitVec 64) (s : Arm64.State) (steps : List SboxStep) (off : Nat)
    (checked : sboxPlanCheck off steps = true) (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 off)
    (scratch : SboxScratch s) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (sboxStepsEvents steps s) (steps.foldl (fun state op => runSboxStep op state) s) := by
  induction steps generalizing s off with
  | nil => exact .nil _ live
  | cons op rest ih =>
    let next := runSboxStep op s
    simp only [sboxPlanCheck, Bool.and_eq_true] at checked
    have replay := sbox_operation_native base s op off checked.1 pc scratch live loaded
    obtain ⟨_, stack, _, status, cursor, _⟩ := sbox_step_effect op s scratch
    have nextPC : next.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (off + 4 * (sboxStepCode op).length) := by
      rw [cursor, pc, BitVec.add_assoc, BitVec.ofNat_add]
    exact replay.append (ih next _ checked.2 nextPC stack (status.trans live) (replay.keeps_code loaded))

theorem sbox_core_native (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = CtrRoutine.sbox.address base + 0x1c#64)
    (scratch : SboxScratch s) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (sboxStepsEvents sboxSteps s) (executeSboxCore s) :=
  sbox_steps_native base s sboxSteps 0x1c sbox_plan_checked pc scratch live loaded

end Crypto.AES128CTR.ARM64
