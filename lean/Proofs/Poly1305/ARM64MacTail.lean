import Proofs.Poly1305.ARM64MacFragments
import Proofs.Poly1305.ARM64BlocksEqual

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.ChaCha20 (readBytes)

def macTailStart (s : Arm64.State) : Word := s.sp + 64#64
def macTailSource (s : Arm64.State) : Word := s.readReg64 .x10
def macTailCount (s : Arm64.State) : Nat := (s.readReg64 .x9).toNat

set_option maxHeartbeats 6200000 in
theorem mac_tail_setup_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (low : s.mem.canWrite (macTailStart s) 8 = true)
    (high : s.mem.canWrite (macTailStart s + 8#64) 8 = true) :
    let out := runDecoded macTailSetup s
    out.mem = writeWords s.mem (macTailStart s) (fun _ => 0#64) 2 ∧
      out.readReg64 .x10 = s.readReg64 .x20 + (s.readReg64 .x22 &&& (-16#64)) ∧
      out.readReg64 .x13 = macTailStart s ∧ out.readReg64 .x11 = 0#64 ∧
      out.readReg64 .x9 = s.readReg64 .x9 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 20#64 := by
  change s.mem.canWrite (s.sp + 64#64) 8 = true at low
  change s.mem.canWrite (s.sp + 64#64 + 8#64) 8 = true at high
  have hi : s.mem.canWrite (s.sp + 72#64) 8 = true := by simpa [BitVec.add_assoc] using high
  simp (config := {decide := true}) [macTailSetup, macTailStart, macMaskFull, macAdd, addImm, setReg, writeWords,
    runDecoded, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execLogicalImm, Arm64.evalLogical,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.shiftVal, Arm64.shift64,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x13, Arm64.Reg.x20, Arm64.Reg.x21,
    Arm64.Reg.x22, addWithCarry64_add, aligned, low, hi, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9700000 in
theorem mac_tail_copy_effect (s : Arm64.State)
    (source : s.mem.canRead (macTailSource s + s.readReg64 .x11) 1 = true)
    (target : s.mem.canWrite (s.readReg64 .x13 + s.readReg64 .x11) 1 = true) :
    let i := s.readReg64 .x11
    let out := runDecoded macTailCopy s
    out.mem = s.mem.write8 (s.readReg64 .x13 + i) (s.mem.read8 (macTailSource s + i)) ∧
      out.readReg64 .x11 = i + 1#64 ∧
      out.pc = (if (i + 1#64).toNat < macTailCount s then s.pc else s.pc + 20#64) ∧
      out.sp = s.sp ∧ out.status = s.status ∧
      out.readReg64 .x10 = s.readReg64 .x10 ∧ out.readReg64 .x13 = s.readReg64 .x13 ∧
      out.readReg64 .x9 = s.readReg64 .x9 ∧ out.readReg64 .x21 = s.readReg64 .x21 := by
  unfold macTailSource at source
  have add := addWithCarry64_add (s.readReg64 .x11) 1#64
  have compare := carry64_sub_ge (s.readReg64 .x11 + 1#64) (s.readReg64 .x9)
  simp (config := {decide := true}) [macTailCopy, macTailSource, macTailCount, addImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.ConditionHolds, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.extendVal, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x21,
    source, target, add, compare, BitVec.add_assoc, BitVec.truncate_eq_setWidth]
  all_goals split <;> simp_all [BitVec.add_assoc]

set_option maxHeartbeats 8500000 in
theorem mac_tail_args_effect (s : Arm64.State)
    (target : s.mem.canWrite (s.readReg64 .x13 + s.readReg64 .x9) 1 = true)
    (low : s.mem.canWrite (macControl s.sp) 8 = true)
    (high : s.mem.canWrite (macControl s.sp + 8#64) 8 = true) :
    let out := runDecoded macTailArgs s
    out.mem = writeWords (s.mem.write8 (s.readReg64 .x13 + s.readReg64 .x9) 1#8) (macControl s.sp)
        (fun i => if i = 0 then 16#64 else 0#64) 2 ∧
      out.readReg64 .x0 = s.sp ∧ out.readReg64 .x1 = s.readReg64 .x13 ∧
      out.readReg64 .x2 = macControl s.sp ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 32#64 := by
  simp only [macControl, BitVec.add_assoc, show (80#64 + 8#64 : Word) = 88#64 by decide] at low high
  simp (config := {decide := true}) [macTailArgs, macControlArgs, macControl, macMove, addImm, setReg,
    writeWords, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execStr, Arm64.execStp,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalLogical, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.extendVal, Arm64.Memory.writeSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64, Arm64.Reg.x0,
    Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x21, target, low, high,
    addWithCarry64_add, BitVec.add_assoc, BitVec.truncate_eq_setWidth]

theorem mac_emit_args_effect (s : Arm64.State) :
    let out := runDecoded macEmitArgs s
    out.readReg64 .x0 = s.sp ∧ out.readReg64 .x1 = s.readReg64 .x21 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [macEmitArgs, macMove, addImm, runDecoded, Arm64.execInstWithSvc, Arm64.evalLogical,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal,
    Arm64.shift64, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x21, addWithCarry64_add, BitVec.add_assoc]

end Crypto.Poly1305.ARM64
