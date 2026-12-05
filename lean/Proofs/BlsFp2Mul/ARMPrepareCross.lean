import Proofs.BlsFp2Mul.ARMOperands
import Proofs.BlsFp2Mul.ARMMemory

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64 addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305 (Word)

def crossAddress (s : Arm64.State) : Word := s.sp + 192#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem cross_right (s : Arm64.State) (align : s.sp &&& 15#64 = 0#64)
    (grants : WriteWords s.mem (crossAddress s) 6) :
    let t := runDecoded crossRight s
    t.mem = writeWords s.mem (crossAddress s) (atLane s 0) 6 ∧
      t.readReg64 .x25 = crossAddress s ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.readReg64 .x26 = s.readReg64 .x26 ∧ t.readReg64 .x28 = s.readReg64 .x28 ∧
      multiplicand t = multiplicand s := by
  have h0 := grants 0 (by decide)
  have h1 := grants 1 (by decide)
  have h2 := grants 2 (by decide)
  have h3 := grants 3 (by decide)
  have h4 := grants 4 (by decide)
  have h5 := grants 5 (by decide)
  simp [crossAddress, BitVec.add_assoc] at h0 h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [crossRight, addPtr, crossAddress, runDecoded, stp,
      Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.State.spAligned, Arm64.AddrMode.baseReg,
      Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, align, writeWords, atLane,
      lane, wideRegisters, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, multiplicand, multiplicandRegisters,
      Arm64.Reg.x0, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14,
      Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x28, Arm64.Reg.lr]

end Crypto.BlsFp2Mul.ARM64
