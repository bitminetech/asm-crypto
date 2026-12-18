import Proofs.BlsG2Decode.ARMImage
import Proofs.BlsG2Uncompress.ARMDispatch
import Proofs.BlsG1Double.ARMResources

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm call_state enter_caller run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents enteredState frameMem)
open Crypto.BlsG2Uncompress.ARM64 (setupEvents)
open Crypto.X25519.Mul.ARM64 (mov)

structure Captured (s t : State) : Prop where
  stack : t.sp = s.sp - 400#64
  source : t.readReg64 .x0 = s.readReg64 .x0
  localPoint : t.readReg64 .x1 = t.sp
  output : t.readReg64 .x20 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 44#64
  live : t.status = s.status

theorem capture_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Captured s (runDecoded capture s) := by
  rw [capture, run_append, enter_caller _ _ aligned frameAligned writable]
  constructor <;>
    simp (config := {decide := true}) [Crypto.Poly1305.ARM64.reserveLocals, enteredState,
      runDecoded, mov, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_sub,
      addWithCarry64_add]

structure SubgroupPrepared (s t : State) : Prop where
  stack : t.sp = s.sp
  localPoint : t.readReg64 .x0 = s.sp
  flag : t.readReg64 .x1 = s.sp + 288#64
  output : t.readReg64 .x20 = s.readReg64 .x20
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 8#64
  live : t.status = s.status
  events : decodedEvents subgroupArgs s = setupEvents s.sp s.pc 2

theorem subgroup_args_effect (s : State) : SubgroupPrepared s (runDecoded subgroupArgs s) := by
  constructor <;>
    simp (config := {decide := true}) [subgroupArgs, runDecoded, addImm, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc,
      addWithCarry64_add, decodedEvents, setupEvents, instructionObservation, dataAccesses]

theorem parser_call_step {base : Address} {s : State}
    (here : s.pc = base + 44#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    let t := execute parserCall s
    LinkedExecution (imageAt base) s [⟨base + 44#64, parserBase base, s.sp, s.sp, []⟩] t ∧
    t.pc = parserBase base ∧ t.readReg64 .lr = base + 48#64 := by
  have run := branch fragments.2.1 (.call _) here (by decide) loaded live live
  have target : (execute parserCall s).pc = parserBase base := by
    rw [parserCall, call_state]
    change s.pc + _ = _
    rw [here]
    simp only [parserBase, BitVec.add_assoc]
    rfl
  have link : (execute parserCall s).readReg64 .lr = base + 48#64 := by
    rw [parserCall, call_state]
    simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, State.setPC, here, BitVec.add_assoc]
  have event : instructionObservation parserCall s =
      ⟨base + 44#64, parserBase base, s.sp, s.sp, []⟩ := by
    change (⟨s.pc, (execute parserCall s).pc, s.sp, s.sp, []⟩ : InstructionObservation) = _
    rw [here, target]
  exact ⟨event ▸ run, target, link⟩

theorem subgroup_call_step {base : Address} {s : State}
    (here : s.pc = base + 60#64) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    let t := execute subgroupCall s
    LinkedExecution (imageAt base) s [⟨base + 60#64, subgroupBase base, s.sp, s.sp, []⟩] t ∧
    t.pc = subgroupBase base ∧ t.readReg64 .lr = base + 64#64 := by
  have run := branch fragments.2.2.2.2.1 (.call _) here (by decide) loaded live live
  have target : (execute subgroupCall s).pc = subgroupBase base := by
    rw [subgroupCall, call_state]
    change s.pc + _ = _
    rw [here]
    simp only [subgroupBase, BitVec.add_assoc]
    rfl
  have link : (execute subgroupCall s).readReg64 .lr = base + 64#64 := by
    rw [subgroupCall, call_state]
    simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, State.setPC, here, BitVec.add_assoc]
  have event : instructionObservation subgroupCall s =
      ⟨base + 60#64, subgroupBase base, s.sp, s.sp, []⟩ := by
    change (⟨s.pc, (execute subgroupCall s).pc, s.sp, s.sp, []⟩ : InstructionObservation) = _
    rw [here, target]
  exact ⟨event ▸ run, target, link⟩

#print axioms capture_effect
#print axioms subgroup_args_effect
#print axioms parser_call_step
#print axioms subgroup_call_step

end Crypto.BlsG2Decode.ARM64
