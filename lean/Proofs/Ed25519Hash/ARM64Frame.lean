import Proofs.Ed25519Hash.ARM64Wrapper

namespace Crypto.Ed25519.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub)

structure EnterGrants (s : State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 32#64) &&& 15#64 = 0#64
  write29 : s.mem.canWrite (s.sp - 32#64) 8 = true
  write30 : s.mem.canWrite (s.sp - 32#64 + 8#64) 8 = true
  write19 : s.mem.canWrite (s.sp - 32#64 + 16#64) 8 = true
  write20 : s.mem.canWrite (s.sp - 32#64 + 24#64) 8 = true

def savedMemory (s : State) :=
  let frame := s.sp - 32#64
  let first := (s.mem.write64 frame (s.readReg64 .x29)).write64 (frame + 8#64) (s.readReg64 .x30)
  (first.write64 (frame + 16#64) (s.readReg64 .x19)).write64 (frame + 24#64) (s.readReg64 .x20)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem enter_effect (s : State) (grant : EnterGrants s) :
    let out := runDecoded wrapperEnter s
    out.pc = s.pc + 16#64 ∧ out.status = s.status ∧ out.sp = s.sp - 336#64 ∧
      out.mem = savedMemory s ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 .x1 = s.readReg64 .x1 ∧
      out.readReg64 .x2 = s.readReg64 .x2 ∧ out.readReg64 .x3 = s.readReg64 .x3 := by
  have align := grant.aligned
  unfold State.spAligned at align
  have frame := grant.frameAligned
  have h29 := grant.write29
  have h30 := grant.write30
  have h19 := grant.write19
  have h20 := grant.write20
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc] at frame h29 h30 h19 h20
  simp (config := {decide := true}) [wrapperEnter, savedMemory, runDecoded, execInstWithSvc,
    execStp, execAddSubImm, evalAddSub, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, State.spAligned, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write, Memory.writeSized,
    addWithCarry64_add, align, frame, h29, h30, h19, h20, BitVec.add_assoc,
    BitVec.sub_eq_add_neg]
  have h := addWithCarry64_sub (s.sp + 18446744073709551584#64) 304#64
  change (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551311#64 true).1 = _ at h
  simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using h

structure ReturnGrants (s : State) : Prop where
  aligned : (s.sp + 304#64) &&& 15#64 = 0#64
  read29 : s.mem.canRead (s.sp + 304#64) 8 = true
  read30 : s.mem.canRead (s.sp + 312#64) 8 = true
  read19 : s.mem.canRead (s.sp + 320#64) 8 = true
  read20 : s.mem.canRead (s.sp + 328#64) 8 = true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem return_effect (s : State) (grant : ReturnGrants s) :
    let out := runDecoded wrapperReturn s
    out.pc = s.mem.read64 (s.sp + 312#64) ∧ out.status = s.status ∧ out.sp = s.sp + 336#64 ∧
      out.mem = s.mem ∧ out.readReg64 .x0 = s.readReg64 .x0 ∧
      out.readReg64 .x19 = s.mem.read64 (s.sp + 320#64) ∧
      out.readReg64 .x20 = s.mem.read64 (s.sp + 328#64) ∧
      out.readReg64 .x29 = s.mem.read64 (s.sp + 304#64) ∧
      out.readReg64 .x30 = s.mem.read64 (s.sp + 312#64) := by
  have align := grant.aligned
  have h29 := grant.read29
  have h30 := grant.read30
  have h19 := grant.read19
  have h20 := grant.read20
  simp (config := {decide := true}) [wrapperReturn, runDecoded, execInstWithSvc, execLdp,
    execAddSubImm, evalAddSub, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    State.spAligned, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, Memory.readSized,
    addWithCarry64_add, align, h29, h30, h19, h20, BitVec.add_assoc]

end Crypto.Ed25519.Hash.ARM64
