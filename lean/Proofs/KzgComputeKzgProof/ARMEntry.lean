import Proofs.KzgComputeKzgProof.ARMControl
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false

namespace Crypto.Kzg.ComputeKzgProof.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Kzg.FrFromU64.ARM64 (branch_reg)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)


set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def beforeLoad : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2,mov .x22 .x3,mov .x23 .x4,mov .x24 .x5,
    .bitfield .W64 .UBFM .x9 .xzr 51 50, .addSubImm .W64 .ADD .x9 .x9 512 true]

def saved (s : State) : State :=
  ((((((((enteredState s 96).writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20 (s.readReg64 .x1)).writeReg64
    .x21 (s.readReg64 .x2)).writeReg64 .x22 (s.readReg64 .x3)).writeReg64 .x23 (s.readReg64 .x4)).writeReg64 .x24 (s.readReg64 .x5)).writeReg64 .x9 2097152).setPC (s.pc + 60#64)

theorem before_effect (s : State) (save : SaveGrants s) :
    runDecoded beforeLoad s = saved s := by
  rw [beforeLoad, run_append, enter_code s 96 save.aligned save.saveAligned save.writes]
  simp (config := {decide := true}) [Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,
    saved,runDecoded,mov,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,
    State.readReg,State.writeReg64,State.readReg64,State.setMem,State.advancePC,State.setPC,
    RegFile.read,RegFile.write,Reg.x20,Reg.x29,Reg.x19,Reg.x0,Reg.x1,Reg.xzr,
    Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x3,Reg.x4,Reg.x5,Reg.x9,Reg.x2,enteredState,BitVec.add_assoc]
  funext i
  by_cases h : i = 9#5 <;> simp [h]
  decide +kernel

def loadSize : Instr := .ldr .W64 .X64 false .x10 (.Offset .x22 0)

theorem load_size (s : State) (read : s.mem.canRead (s.readReg64 .x22) 8 = true) :
    execute loadSize s = (s.writeReg64 .x10 (s.mem.read64 (s.readReg64 .x22))).advancePC := by
  have grant : s.mem.canRead (s.regs.read 22#5) 8 = true := read
  simp [loadSize, execute, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.setPC, State.advancePC, MemWidth.bytes, Memory.readSized,grant]

def captured (s : State) : State :=
  ((saved s).writeReg64 .x10 ((frameMem s 96).read64 (s.readReg64 .x3))).advancePC

theorem enter_effect (s : State) (save : SaveGrants s)
    (read : (frameMem s 96).canRead (s.readReg64 .x3) 8 = true) :
    runDecoded (enterCode ++ [capacityBranch]) s =
      ((captured s).setPState (AddWithCarry64 ((frameMem s 96).read64 (s.readReg64 .x3))
        (~~~2097152#64) true).2).setPC
        (s.pc + if 2097152 ≤ ((frameMem s 96).read64 (s.readReg64 .x3)).toNat then 72#64 else 200#64) := by
  change runDecoded (beforeLoad ++ [loadSize, compareSize, capacityBranch]) s = _
  rw [run_append,before_effect s save]
  change execute capacityBranch (execute compareSize (execute loadSize (saved s))) = _
  rw [load_size _ (by exact read),capacity_effect]
  change ((captured s).setPState (AddWithCarry64 ((frameMem s 96).read64 (s.readReg64 .x3))
       (~~~2097152#64) true).2).setPC (s.pc + 60#64 + 4#64 +
       if 2097152 ≤ ((frameMem s 96).read64 (s.readReg64 .x3)).toNat then 8#64 else 136#64) = _
  split <;> simp only [BitVec.add_assoc] <;> rfl

end Crypto.Kzg.ComputeKzgProof.ARM64
