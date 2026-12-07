import Proofs.BlsFp2Sqrt.ARMCheckTrace
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append addImm)

def outputPrefix := selectResult.take 8

def outputLimb (s : State) (imaginary : Bool) : BitVec 64 :=
  if s.pstate.z == imaginary then s.mem.read64 (s.readReg64 .x13)
  else s.mem.read64 (s.readReg64 .x13 + 48#64)

def outputMemory (s : State) : Memory :=
  (s.mem.write64 (s.readReg64 .x14) (outputLimb s false)).write64
    (s.readReg64 .x14 + 48#64) (outputLimb s true)

def coefficientsWritten (s : State) : State :=
  s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x13))
    |>.writeReg64 .x10 (s.mem.read64 (s.readReg64 .x13 + 48#64))
    |>.writeReg64 .x11 (outputLimb s false)
    |>.writeReg64 .x12 (outputLimb s true)
    |>.setMem (outputMemory s)
    |>.writeReg64 .x13 (s.readReg64 .x13 + 8#64)
    |>.writeReg64 .x14 (s.readReg64 .x14 + 8#64)
    |>.setPC (s.pc + 32#64)

structure CoefficientPermits (s : State) : Prop where
  real : s.mem.canRead (s.readReg64 .x13) 8 = true
  imag : s.mem.canRead (s.readReg64 .x13 + 48#64) 8 = true
  realOut : s.mem.canWrite (s.readReg64 .x14) 8 = true
  imagOut : s.mem.canWrite (s.readReg64 .x14 + 48#64) 8 = true

theorem coefficient_step (s : State) (permits : CoefficientPermits s) :
    runDecoded outputPrefix s = coefficientsWritten s := by
  rcases permits with ⟨real, imag, realOut, imagOut⟩
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at real imag realOut imagOut
  cases swap : s.pstate.z <;>
    simp (config := {decide := true}) [outputPrefix, selectResult, outputMemory, outputLimb, coefficientsWritten,
      loadAt, runDecoded, execInstWithSvc, execLdr, execStr, execCondSelect, ConditionHolds,
      execAddSubImm, evalAddSub, addWithCarry64_add, addImm,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.setMem,
      Memory.readSized, Memory.writeSized, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      real, imag, realOut, imagOut, swap, BitVec.add_assoc]

theorem output_step (s : State) (permits : CoefficientPermits s) :
    runDecoded selectResult s =
      ((coefficientsWritten s).writeReg64 .x16 (s.readReg64 .x16 - 1#64)).setPC
        (if s.readReg64 .x16 = 1#64 then s.pc + 40#64 else s.pc) := by
  rw [show selectResult = outputPrefix ++ tail (-36#64) by decide +kernel, run_append,
    coefficient_step s permits, tail_state]
  have counter : (coefficientsWritten s).readReg64 .x16 = s.readReg64 .x16 := rfl
  have pc : (coefficientsWritten s).pc = s.pc + 32#64 := rfl
  rw [counter, pc]
  split <;> simp [BitVec.add_assoc]

end Crypto.BlsFp2Sqrt.ARM64
