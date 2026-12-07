import Proofs.BlsFp2Sqrt.ARMCheckTrace

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)

def deltaPrefix : List Instr := selectDelta.take 4

def deltaWord (s : State) : BitVec 64 :=
  if s.pstate.z then s.mem.read64 (s.readReg64 .x13) else s.mem.read64 (s.readReg64 .x14)

def deltaSelected (s : State) : State :=
  s.writeReg64 .x13 (s.readReg64 .x13 + 8#64)
    |>.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x13))
    |>.writeReg64 .x10 (s.mem.read64 (s.readReg64 .x14))
    |>.writeReg64 .x9 (deltaWord s)
    |>.writeReg64 .x14 (s.readReg64 .x14 + 8#64)
    |>.setMem (s.mem.write64 (s.readReg64 .x14) (deltaWord s))
    |>.setPC (s.pc + 16#64)

theorem delta_prefix_state (s : State) (source : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (target : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (store : s.mem.canWrite (s.readReg64 .x14) 8 = true) :
    runDecoded deltaPrefix s = deltaSelected s := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at source target store
  cases zero : s.pstate.z <;>
    simp (config := {decide := true}) [deltaSelected, deltaWord, deltaPrefix, selectDelta, loadAdvance, loadAt,
      runDecoded, execInstWithSvc, execLdr, execStr, execCondSelect, ConditionHolds,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.setMem,
      Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      source, target, store, zero, BitVec.add_assoc]

theorem delta_step (s : State) (source : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (target : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (store : s.mem.canWrite (s.readReg64 .x14) 8 = true) :
    runDecoded selectDelta s =
      ((deltaSelected s).writeReg64 .x16 (s.readReg64 .x16 - 1#64)).setPC
        (if s.readReg64 .x16 = 1#64 then s.pc + 24#64 else s.pc) := by
  rw [show selectDelta = deltaPrefix ++ tail (-20#64) by decide +kernel, run_append,
    delta_prefix_state s source target store, tail_state]
  have counter : (deltaSelected s).readReg64 .x16 = s.readReg64 .x16 := rfl
  have pc : (deltaSelected s).pc = s.pc + 16#64 := rfl
  rw [counter, pc]
  split <;> simp [BitVec.add_assoc]

end Crypto.BlsFp2Sqrt.ARM64
