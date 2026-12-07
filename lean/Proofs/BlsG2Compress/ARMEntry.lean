import Proofs.BlsG2Compress.ARMScan
import Proofs.BlsG2Compress.ChildEncoding

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add instructionObservation InstructionObservation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem decodedEvents decodedEvents_append)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double.ARM64 (compare)

abbrev Addr := BitVec 64

def captured (s : State) := runDecoded capture s

def scanned (s : State) := runDecoded scan s

def marked (s : State) := runDecoded [compare, infinityFlag] (scanned s)

structure CaptureFacts (s t : State) : Prop where
  input : t.readReg64 .x19 = s.readReg64 .x0
  output : t.readReg64 .x20 = s.readReg64 .x1
  stack : t.sp = s.sp - 304#64
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 40#64
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : State) (align : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true) :
    CaptureFacts s (captured s) := by
  unfold captured capture
  rw [run_append, enter_caller _ _ align frameAligned write]
  constructor <;>
    simp (config := {decide := true}) [reserveLocals, enteredState, runDecoded, move,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_sub]

structure ScanFacts (s t : State) : Prop where
  reduced : t.readReg64 .x9 = ((readWords s.mem (s.readReg64 .x19 + 192#64)).orReduce |||
    (readWords s.mem (s.readReg64 .x19 + 240#64)).orReduce)
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 80#64
  live : t.status = s.status

theorem scan_effect (s : State) (read : ∀ i : Fin 12, s.mem.canRead
      (s.readReg64 .x19 + 192#64 + BitVec.ofNat 64 (8*i.val)) 8 = true) :
    ScanFacts s (scanned s) ∧ decodedEvents scan s =
      [observation s.pc s.sp [], observation (s.pc + 4#64) s.sp []] ++
      pairEvents (s.pc + 8#64) s.sp (s.readReg64 .x19 + 192#64) 6 := by
  have ⟨setup, setupTrace⟩ := scan_setup s
  let start := runDecoded scanSetup s
  have reads (i : Nat) (fit : i < 2*6) :
      start.mem.canRead (start.readReg64 .x12 + BitVec.ofNat 64 (8*i)) 8 = true := by
    rw [setup.memory, setup.pointer]
    exact read ⟨i, fit⟩
  have ⟨pairs, trace⟩ := scan_pairs 6 start reads
  have split : scan = scanSetup ++ scanPairs 6 := rfl
  unfold scanned
  rw [split, run_append, decodedEvents_append, setupTrace, trace, setup.pc, setup.stack, setup.pointer]
  refine ⟨⟨?_, pairs.input.trans setup.input, pairs.output.trans setup.output,
    pairs.stack.trans setup.stack, pairs.memory.trans setup.memory, ?_, pairs.live.trans setup.live⟩, rfl⟩
  · rw [pairs.reduced, setup.memory, setup.pointer, setup.reduced]
    simp [pairWords, readWords, Words.orReduce, BitVec.add_assoc, BitVec.or_assoc]
  · rw [pairs.pc, setup.pc, BitVec.add_assoc]
    rfl

private theorem cmp_zero (w : BitVec 64) :
    (Arm64.evalAddSub .W64 .SUBS w 0).2.map Arm64.PState.z = some (w == 0#64) := by
  have sum : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by bv_kernel
  simp [Arm64.evalAddSub, Arm64.AddWithCarry64, sum]

private theorem cmp_effect (s : State) : (execute compare s).pstate.z = (s.readReg64 .x9 == 0#64) := by
  have cmp := cmp_zero (s.readReg64 .x9)
  change some (Arm64.AddWithCarry64 (s.readReg64 .x9) 18446744073709551615#64 true).2.z = _ at cmp
  change (Arm64.AddWithCarry64 (s.readReg64 .x9) 18446744073709551615#64 true).2.z = _
  exact Option.some.inj cmp

theorem flag_effect (s : State) :
    (execute infinityFlag s).readReg64 .x21 = BitVec.ofNat 64 s.pstate.z.toNat ∧
      (execute infinityFlag s).readReg64 .x19 = s.readReg64 .x19 ∧
      (execute infinityFlag s).readReg64 .x20 = s.readReg64 .x20 ∧
      (execute infinityFlag s).sp = s.sp ∧ (execute infinityFlag s).mem = s.mem ∧
      (execute infinityFlag s).pc = s.pc + 4#64 ∧ (execute infinityFlag s).status = s.status := by
  cases h : s.pstate.z <;>
    simp (config := {decide := true}) [infinityFlag, execute, Arm64.execInstWithSvc,
      Arm64.execCondSelect, Arm64.ConditionHolds, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, h]

set_option maxRecDepth 18000 in
theorem scan_flag (s : State) (read : ∀ i : Fin 12, s.mem.canRead
    (s.readReg64 .x19 + 192#64 + BitVec.ofNat 64 (8*i.val)) 8 = true) :
    (marked s).readReg64 .x21 = BitVec.ofNat 64
      (((readWords s.mem (s.readReg64 .x19 + 192#64)).orReduce |||
        (readWords s.mem (s.readReg64 .x19 + 240#64)).orReduce) == 0#64).toNat := by
  change (execute infinityFlag (execute compare (scanned s))).readReg64 .x21 = _
  rw [(flag_effect _).1, cmp_effect, (scan_effect s read).1.reduced]

theorem compare_effect (s : State) :
    (execute compare s).readReg64 .x19 = s.readReg64 .x19 ∧
      (execute compare s).readReg64 .x20 = s.readReg64 .x20 ∧
      (execute compare s).sp = s.sp ∧ (execute compare s).mem = s.mem ∧
      (execute compare s).pc = s.pc + 4#64 ∧ (execute compare s).status = s.status :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compare_observation (s : State) :
    instructionObservation compare s = observation s.pc s.sp [] := rfl

theorem flag_observation (s : State) :
    instructionObservation infinityFlag s = observation s.pc s.sp [] := by
  obtain ⟨_, _, _, sp, _, pc, _⟩ := flag_effect s
  change (⟨s.pc, (execute infinityFlag s).pc, s.sp, (execute infinityFlag s).sp, []⟩ : InstructionObservation) = _
  rw [sp, pc]
  rfl


end Crypto.BlsG2Compress.ARM64
