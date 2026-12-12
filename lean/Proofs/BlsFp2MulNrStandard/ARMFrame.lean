import Proofs.BlsFp2MulNrStandard.ARMCode
import Proofs.HMACSHA256.ARM64Frame
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (writeWords savedRegister)

def savedMemory (s : Arm64.State) : Arm64.Memory :=
  writeWords s.mem (s.sp - 48#64) (fun i => s.readReg64 (savedRegister i)) 6

def reserved (s : Arm64.State) : Arm64.State :=
  let stack := s.sp - 48#64
  let saved := ((s.setMem (savedMemory s)).writeReg64 .sp stack).writeReg64 .x29 stack
  saved.setPC (s.pc + 16#64)

def entered (s : Arm64.State) : Arm64.State :=
  let first := (reserved s).writeReg64 .x19 (s.readReg64 .x0)
  let second := first.writeReg64 .x21 (s.readReg64 .x1)
  let third := second.writeReg64 .x20 (s.readReg64 .x0 + 48#64)
  let fourth := third.writeReg64 .x1 (s.readReg64 .x0 + 48#64)
  let fifth := fourth.writeReg64 .x2 (s.readReg64 .x1)
  fifth.setPC (s.pc + 36#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem enter_effect (s : Arm64.State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 48#64) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 6, s.mem.canWrite (s.sp - 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded enter s = entered s := by
  have w0 : s.mem.canWrite (s.sp - 48#64) 8 = true := by simpa using canWrite ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp - 48#64 + 8#64) 8 = true := canWrite ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp - 48#64 + 16#64) 8 = true := canWrite ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp - 48#64 + 24#64) 8 = true := canWrite ⟨3, by decide⟩
  have w4 : s.mem.canWrite (s.sp - 48#64 + 32#64) 8 = true := canWrite ⟨4, by decide⟩
  have w5 : s.mem.canWrite (s.sp - 48#64 + 40#64) 8 = true := canWrite ⟨5, by decide⟩
  have oldAligned : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have addr (off : Word) : s.sp - 48#64 + off = s.sp + (18446744073709551568#64 + off) := by
    bv_omega
  have base : s.sp - 48#64 = s.sp + 18446744073709551568#64 := by bv_omega
  rw [base] at frameAligned w0
  rw [addr, show 18446744073709551568#64 + 8#64 = 18446744073709551576#64 by decide +kernel] at w1
  rw [addr, show 18446744073709551568#64 + 16#64 = 18446744073709551584#64 by decide +kernel] at w2
  rw [addr, show 18446744073709551568#64 + 24#64 = 18446744073709551592#64 by decide +kernel] at w3
  rw [addr, show 18446744073709551568#64 + 32#64 = 18446744073709551600#64 by decide +kernel] at w4
  rw [addr, show 18446744073709551568#64 + 40#64 = 18446744073709551608#64 by decide +kernel] at w5
  have split : enter = (enter.take 4) ++ enter.drop 4 := rfl
  have reserve : runDecoded (enter.take 4) s = reserved s := by
    simp (config := {decide := true, maxDischargeDepth := 64}) [enter, runDecoded,
      Crypto.Poly1305.ARM64.addImm, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
      Arm64.State.spAligned, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setMem,
      Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc, BitVec.sub_eq_add_neg,
      addWithCarry64_add, Arm64.Reg.x29, Arm64.Reg.lr, Arm64.Reg.x19, Arm64.Reg.x20,
      Arm64.Reg.x21, Arm64.Reg.x22, reserved, savedMemory, writeWords, savedRegister,
      oldAligned, frameAligned, w0, w1, w2, w3, w4, w5]
  conv_lhs => rw [split, Crypto.Poly1305.ARM64.run_append, reserve]
  simp (config := {decide := true}) [enter, runDecoded, entered, reserved,
    Crypto.BlsFp12Conjugate.ARM64.move, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Crypto.Poly1305.ARM64.addImm, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.checkRegSPAligned,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x29]

def setUpper (s : Arm64.State) : Arm64.State :=
  let a := s.writeReg64 .x0 (s.readReg64 .x19)
  let b := a.writeReg64 .x1 (s.readReg64 .x20)
  let out := b.writeReg64 .x2 (s.readReg64 .x21 + 48#64)
  out.setPC (s.pc + 12#64)

theorem upper_effect (s : Arm64.State) : runDecoded upperArgs s = setUpper s := by
  simp (config := {decide := true}) [upperArgs, runDecoded, setUpper,
    Crypto.Poly1305.ARM64.addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkRegSPAligned,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21]

def returned (s : Arm64.State) : Arm64.State :=
  let restore (t : Arm64.State) (r : Arm64.Reg) (off : Word) :=
    t.writeReg64 r (s.mem.read64 (s.sp + off))
  let first := restore (restore s .x21 32#64) .x22 40#64
  let second := restore (restore first .x19 16#64) .x20 24#64
  let last := restore (restore second .x29 0#64) .lr 8#64
  (last.writeReg64 .sp (s.sp + 48#64)).setPC (s.mem.read64 (s.sp + 8#64))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem leave_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 6, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded leave s = returned s := by
  have r0 : s.mem.canRead s.sp 8 = true := by simpa using canRead ⟨0, by decide⟩
  have r1 : s.mem.canRead (s.sp + 8#64) 8 = true := canRead ⟨1, by decide⟩
  have r2 : s.mem.canRead (s.sp + 16#64) 8 = true := canRead ⟨2, by decide⟩
  have r3 : s.mem.canRead (s.sp + 24#64) 8 = true := canRead ⟨3, by decide⟩
  have r4 : s.mem.canRead (s.sp + 32#64) 8 = true := canRead ⟨4, by decide⟩
  have r5 : s.mem.canRead (s.sp + 40#64) 8 = true := canRead ⟨5, by decide⟩
  simp (config := {decide := true, maxDischargeDepth := 64}) [leave, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.State.writeReg,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, BitVec.add_assoc, returned,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x29, Arm64.Reg.lr,
    Arm64.State.spAligned, beq_iff_eq.mp aligned, r0, r1, r2, r3, r4, r5]

end Crypto.BlsFp2MulNrStandard.ARM64
