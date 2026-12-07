import Proofs.BlsG1Compress.ARMCode
import Proofs.BlsG1Compress.ChildEncoding

namespace Crypto.BlsG1Compress.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double.ARM64 (zeroTest zero_effect)

def captured (s : State) := runDecoded capture s

def marked (s : State) := execute infinityFlag s

structure CaptureResult (s t : State) : Prop where
  input : t.readReg64 .x20 = s.readReg64 .x0
  output : t.readReg64 .x19 = s.readReg64 .x1
  stack : t.sp = s.sp - 208#64
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 40#64
  live : t.status = s.status

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem capture_effect (s : State) (align : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true) :
    CaptureResult s (captured s) := by
  unfold captured
  change CaptureResult s (runDecoded (callerEnter 112 ++ [move .x20 .x0, move .x19 .x1]) s)
  rw [run_append, enter_caller _ _ align frameAligned write]
  constructor <;>
    simp (config := {decide := true}) [reserveLocals, enteredState, runDecoded, move,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_sub]

theorem flag_effect (s : State) :
    (marked s).readReg64 .x21 = BitVec.ofNat 64 s.pstate.z.toNat ∧
      (marked s).readReg64 .x20 = s.readReg64 .x20 ∧
      (marked s).readReg64 .x19 = s.readReg64 .x19 ∧
      (marked s).sp = s.sp ∧ (marked s).mem = s.mem ∧
      (marked s).pc = s.pc + 4#64 ∧ (marked s).status = s.status := by
  cases h : s.pstate.z <;>
    simp (config := {decide := true}) [marked, infinityFlag, execute, Arm64.execInstWithSvc,
      Arm64.execCondSelect, Arm64.ConditionHolds, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, h]

theorem zero_flag (s : State)
    (source : TableReads s.mem (s.readReg64 .x20 + 96#64)) :
    let t := marked (runDecoded zeroTest s)
    t.readReg64 .x21 = BitVec.ofNat 64 ((readWords s.mem (s.readReg64 .x20 + 96#64)).value == 0).toNat ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧ t.pc = s.pc + 52#64 ∧ t.status = s.status := by
  have scanned := zero_effect s source
  obtain ⟨flag, input, output, stack, mem, pc, status⟩ := flag_effect (runDecoded zeroTest s)
  exact ⟨flag.trans (congrArg (fun b : Bool => BitVec.ofNat 64 b.toNat) scanned.zero),
    output.trans scanned.output, input.trans scanned.input, stack.trans scanned.stack,
    mem.trans scanned.memory, by rw [pc, scanned.pc, BitVec.add_assoc]; rfl,
    status.trans scanned.status⟩

end Crypto.BlsG1Compress.ARM64
