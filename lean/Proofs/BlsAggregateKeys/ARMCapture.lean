import Proofs.BlsAggregateKeys.ARMFrame
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.X25519Mul.ARM64Program
import Proofs.Poly1305.ARM64Blocks

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm enter_caller run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents enteredState frameMem)
open Crypto.X25519.Mul.ARM64 (mov)

open Crypto.Poly1305.ARM64 (callerEnter callerLeave)
def initial := callerEnter 432 ++ [mov .x19 .x0, mov .x20 .x1]
def loadHeader : Arm64.Instr := .ldp .W64 false .x21 .x22 (.Offset .x19 8#64)
def emptyGate : Arm64.Instr := .cbz .W64 false .x22 284#64

theorem capture_bytes : capture = initial ++ [loadHeader, emptyGate] := by decide +kernel

structure Initialized (s t : State) : Prop where
  stack : t.sp = s.sp - 528#64
  source : t.readReg64 .x19 = s.readReg64 .x0
  output : t.readReg64 .x20 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 40#64
  live : t.status = s.status

theorem initial_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Initialized s (runDecoded initial s) := by
  rw [initial, run_append, enter_caller _ _ aligned frameAligned writable]
  constructor <;>
    simp (config := {decide := true}) [Crypto.Poly1305.ARM64.reserveLocals, enteredState,
      runDecoded, mov, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_sub,
      addWithCarry64_add]


theorem empty_step (s : State) :
    execute emptyGate s = s.setPC (s.pc + if s.readReg64 .x22 = 0#64 then 284#64 else 4#64) := by
  by_cases h : s.readReg64 .x22 = 0#64
  · have read : s.readReg .W64 .x22 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [emptyGate, execute, Arm64.execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x22 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [emptyGate, execute, Arm64.execInstWithSvc, read, h, State.advancePC, State.setPC]

def headerState (t : State) : State :=
  let p := t.readReg64 .x19
  ((t.writeReg64 .x21 (t.mem.read64 (p+8#64))).writeReg64 .x22
    (t.mem.read64 (p+16#64))).advancePC

theorem load_header (s : State)
    (offset : s.mem.canRead (s.readReg64 .x19 + 8#64) 8 = true)
    (count : s.mem.canRead (s.readReg64 .x19 + 16#64) 8 = true) :
    execute loadHeader s = headerState s := by
  simp (config := {decide := true}) [execute,loadHeader,headerState,Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, State.writeReg, State.readReg,
    BitVec.truncate_eq_setWidth, BitVec.add_assoc, offset, count]

end Crypto.BlsAggregateKeys.ARM64
