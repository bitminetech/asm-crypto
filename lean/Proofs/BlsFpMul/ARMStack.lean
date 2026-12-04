import Proofs.BlsFpMul.ARMEntryBody
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.BlsFpMul.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (subImm addImm)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.ARM64.Imported (addWithCarry64_add)

def saveWord (s : Arm64.State) (i : Nat) : Word :=
  match i with
  | 0 => s.readReg64 .x19
  | 1 => s.readReg64 .x20
  | 2 => s.readReg64 .x21
  | _ => s.readReg64 .x22

def frameMemory (s : Arm64.State) : Arm64.Memory :=
  writeWords s.mem (s.sp - 32#64) (saveWord s) 4

def entered (s : Arm64.State) : Arm64.State :=
  ((s.setMem (frameMemory s)).writeReg64 .sp (s.sp - 32#64)).setPC (s.pc + 12#64)

private theorem subtract_frame (x : Word) :
    (Arm64.AddWithCarry64 x 18446744073709551583#64 true).1 = x - 32#64 :=
  Crypto.ARM64.Imported.addWithCarry64_sub x 32#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem enter_effect (s : Arm64.State)
    (aligned : (s.sp - 32#64) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 4, s.mem.canWrite (s.sp - 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded enterFrame s = entered s := by
  have w0 : s.mem.canWrite (s.sp - 32#64) 8 = true := by simpa using canWrite 0
  have w1 : s.mem.canWrite (s.sp - 32#64 + 8#64) 8 = true := canWrite 1
  have w2 : s.mem.canWrite (s.sp - 32#64 + 16#64) 8 = true := canWrite 2
  have w3 : s.mem.canWrite (s.sp - 32#64 + 24#64) 8 = true := canWrite 3
  have base (x : Word) : x - 32#64 = x + 18446744073709551584#64 := BitVec.sub_eq_add_neg _ _
  rw [base] at aligned w0 w1 w2 w3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at w1 w2 w3
  simp (config := { decide := true, maxDischargeDepth := 64 }) [enterFrame, subImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    BitVec.add_assoc, subtract_frame, base, addWithCarry64_add, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x21, Arm64.Reg.x22, entered, frameMemory, writeWords, saveWord,
    w0, w1, w2, w3, Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.setMem, Arm64.RegFile.write, Arm64.RegFile.read,
    Arm64.State.spAligned, aligned]

def restored (s : Arm64.State) : Arm64.State :=
  let out := (s.writeReg64 .x21 (s.mem.read64 (s.sp + 16#64))).writeReg64 .x22 (s.mem.read64 (s.sp + 24#64))
  let out := (out.writeReg64 .x19 (s.mem.read64 s.sp)).writeReg64 .x20 (s.mem.read64 (s.sp + 8#64))
  (out.writeReg64 .sp (s.sp + 32#64)).setPC (s.readReg64 .lr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem leave_effect (s : Arm64.State)
    (aligned : s.sp &&& 15#64 = 0#64)
    (canRead : ∀ i : Fin 4, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded leaveFrame s = restored s := by
  have r0 : s.mem.canRead s.sp 8 = true := by simpa using canRead 0
  have r1 : s.mem.canRead (s.sp + 8#64) 8 = true := canRead 1
  have r2 : s.mem.canRead (s.sp + 16#64) 8 = true := canRead 2
  have r3 : s.mem.canRead (s.sp + 24#64) 8 = true := canRead 3
  simp (config := { decide := true, maxDischargeDepth := 64 }) [leaveFrame, addImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
    BitVec.add_assoc, addWithCarry64_add, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
    Arm64.Reg.lr, restored, r0, r1, r2, r3, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setMem, Arm64.RegFile.write, Arm64.RegFile.read,
    Arm64.State.spAligned, aligned]

end Crypto.BlsFpMul.ARM64
