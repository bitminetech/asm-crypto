import Proofs.BlsFastAggregateVerifyCached.ARMZero

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Scan

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)


open Crypto.BlsG1Double.ARM64 (testPair scanEvents pairAccesses observation)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine)


open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)

def tested (s : State) := runDecoded (zeroTest ++ [branch]) s

theorem taken (s : State) : runDecoded [branch] s =
    s.setPC (s.pc + if s.pstate.z then 28#64 else 4#64) := by
  cases h : s.pstate.z <;> simp [branch,runDecoded,Arm64.execInstWithSvc,Arm64.ConditionHolds,h,
    State.advancePC,State.setPC]

structure Result (s t : State) : Prop where
  pc : t.pc = s.pc + if (readWords s.mem (s.sp+96#64)).value == 0 then 76#64 else 52#64
  sp : t.sp = s.sp
  stable : Shift.Stable s t
  mem : t.mem = s.mem
  status : t.status = s.status

theorem result (s : State) (reads : TableReads s.mem (s.sp+96#64)) :
    Result s (tested s) := by
  have p := scan_effect s reads
  rw [tested,run_append,taken,compared_zero s reads]
  have same : runDecoded zeroTest s = execute compare (scanned s) := by
    rw [zeroTest,run_append];rfl
  have pc : (runDecoded zeroTest s).pc = s.pc+48#64 := by
    rw [same]
    change (scanned s).pc + 4#64 = _
    rw [p.pc,BitVec.add_assoc];rfl
  rw [pc,same]
  refine ⟨?_,p.stack,p.stable,p.memory,p.status⟩
  simp only [State.setPC]
  split <;> rw [BitVec.add_assoc] <;> rfl

def scanLog (s : State) :=
  scanEvents s.pc s.sp (s.sp+96#64) ++ [⟨s.pc+48#64,(tested s).pc,s.sp,s.sp,[]⟩]

theorem scan_log (s : State) (reads : TableReads s.mem (s.sp+96#64)) :
    decodedEvents (zeroTest ++ [branch]) s = scanLog s := by
  have p := scan_effect s reads
  have pc : (runDecoded zeroTest s).pc = s.pc+48#64 := by
    rw [zeroTest,run_append]
    change (scanned s).pc + 4#64 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have sp : (runDecoded zeroTest s).sp = s.sp := by rw [zeroTest,run_append];exact p.stack
  rw [decodedEvents_append,zero_trace s reads,scanLog,tested,run_append]
  generalize runDecoded zeroTest s = u at *
  simp only [decodedEvents,instructionObservation,pc,sp]
  cases h : u.pstate.z <;> simp [branch,Arm64.execInstWithSvc,Arm64.ConditionHolds,h,State.setPC,
    State.advancePC,runDecoded,dataAccesses,sp]

theorem path {base : Crypto.Baseline.Address} (s : State) (pc : s.pc = base+588#64)
    (image : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (reads : TableReads s.mem (s.sp+96#64)) :
    LinkedExecution (imageAt base) s (scanLog s) (tested s) := by
  rw [← scan_log s reads]
  exact Shift.segment checked pc image ((result s reads).status.trans live)

#print axioms taken
#print axioms result
#print axioms scan_log
#print axioms path

end Crypto.BlsFastAggregateVerifyCached.ARM64.Scan
