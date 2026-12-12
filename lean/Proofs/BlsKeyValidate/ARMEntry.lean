import Proofs.BlsKeyValidate.ARMImage
import Proofs.BlsG1Uncompress.ARMDispatch
import Proofs.BlsG1Double.ARMResources

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.BlsKeyValidate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm call_state enter_caller run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents enteredState frameMem)
open Crypto.BlsG1Uncompress.ARM64 (setupEvents)
open Crypto.X25519.Mul.ARM64 (mov)

structure Captured (s t : State) : Prop where
  stack : t.sp = s.sp - 240#64
  source : t.readReg64 .x0 = s.readReg64 .x0
  localPoint : t.readReg64 .x1 = t.sp
  output : t.readReg64 .x20 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 40#64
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

theorem point_call_step {base : Address} {s : State}
    (here : s.pc = base + 40#64) (live : s.status = .Running)
    (loaded : (imageAt base (.inl ())).CodeLoaded s.mem) :
    let t := execute pointCall s
    LinkedExecution (imageAt base) s [⟨base + 40#64, pointBase base, s.sp, s.sp, []⟩] t ∧
    t.pc = pointBase base ∧ t.readReg64 .lr = base + 44#64 := by
  have run := branch fragments.2.1 (.call _) here (by decide) loaded live live
  have target : (execute pointCall s).pc = pointBase base := by
    rw [pointCall, call_state]
    change s.pc + _ = _
    rw [here]
    simp only [pointBase, BitVec.add_assoc]
    rfl
  have link : (execute pointCall s).readReg64 .lr = base + 44#64 := by
    rw [pointCall, call_state]
    simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, State.setPC, here, BitVec.add_assoc]
  have event : instructionObservation pointCall s =
      ⟨base + 40#64, pointBase base, s.sp, s.sp, []⟩ := by
    change (⟨s.pc, (execute pointCall s).pc, s.sp, s.sp, []⟩ : InstructionObservation) = _
    rw [here, target]
  exact ⟨event ▸ run, target, link⟩

end Crypto.BlsKeyValidate.ARM64
