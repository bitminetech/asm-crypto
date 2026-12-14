import Proofs.AES128CTR.ARM64ExpandRcon
import Proofs.AES128CTR.ARM64EncryptControl
import Proofs.ARM64.ImportedZeroPad
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256.ARM64 (decodeChunk)

def subWordBuffer (s : Arm64.State) : BitVec 64 := s.sp + 176#64

def clearSubWordPair (i : Nat) : Arm64.Instr :=
  .stp .W64 .xzr .xzr (.Offset .sp (BitVec.ofNat 64 (176 + 16 * i)))

def clearSubWordCode : List Arm64.Instr :=
  [clearSubWordPair 0, clearSubWordPair 1, clearSubWordPair 2, clearSubWordPair 3]
def storeSubWord : Arm64.Instr := .str .W32 .x23 (.Offset .sp 176#64)

def subWordDirectionDisplacement (mode : BitVec 16) : BitVec 64 :=
  if mode = 0#16 then 0xe2c#64 else 0xe20#64

def subWordArguments (mode : BitVec 16) : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 176#12 false, .adr false .x1 (subWordDirectionDisplacement mode)]

def subWordSboxArgument : Arm64.Instr := .addSubImm .W64 .ADD .x0 .sp 176#12 false

set_option maxRecDepth 4096 in
theorem subword_prepare_bound :
    ((expandInstructions.drop (0x4c / 4)).take 13).mapM decodeChunk =
      some (clearSubWordCode ++ [storeSubWord] ++ subWordArguments 0 ++ [.bl 0x248#64] ++
        [subWordSboxArgument, .bl 0x580#64] ++ subWordArguments 1 ++ [.bl 0x234#64]) := by
  decide +kernel

theorem subword_arguments_effect (s : Arm64.State) (mode : BitVec 16) :
    let out := runDecoded (subWordArguments mode) s
    out.readReg64 .x0 = subWordBuffer s ∧ out.readReg64 .x1 = s.pc + 4#64 + subWordDirectionDisplacement mode ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 8#64 ∧
      out.readReg64 .x22 = s.readReg64 .x22 := by
  simp (config := {decide := true}) [subWordArguments, subWordBuffer, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.execMoveWide, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

set_option maxRecDepth 4096 in
theorem clear_subword_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (writable : ∀ i : Fin 8, s.mem.canWrite (subWordBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded clearSubWordCode s
    out.mem = writeWords s.mem (subWordBuffer s) (fun _ => 0#64) 8 ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 16#64 ∧ out.regs = s.regs := by
  have grant (i : Fin 8) : s.mem.canWrite (s.sp + BitVec.ofNat 64 (176 + 8 * i.val)) 8 = true := by
    simpa only [subWordBuffer, BitVec.ofNat_add, BitVec.add_assoc] using writable i
  have w0 : s.mem.canWrite (s.sp + 176#64) 8 = true := grant 0
  have w1 : s.mem.canWrite (s.sp + 184#64) 8 = true := grant 1
  have w2 : s.mem.canWrite (s.sp + 192#64) 8 = true := grant 2
  have w3 : s.mem.canWrite (s.sp + 200#64) 8 = true := grant 3
  have w4 : s.mem.canWrite (s.sp + 208#64) 8 = true := grant 4
  have w5 : s.mem.canWrite (s.sp + 216#64) 8 = true := grant 5
  have w6 : s.mem.canWrite (s.sp + 224#64) 8 = true := grant 6
  have w7 : s.mem.canWrite (s.sp + 232#64) 8 = true := grant 7
  simp only [Arm64.State.spAligned] at aligned
  simp (config := {decide := true}) [clearSubWordCode, clearSubWordPair, runDecoded,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.readReg, Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.spAligned,
    Arm64.Memory.writeSized,
    writeWords, aligned, subWordBuffer, BitVec.add_assoc,
    w0, w1, w2, w3, w4, w5, w6, w7]

theorem store_subword_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (subWordBuffer s) 4 = true) :
    let out := runDecoded [storeSubWord] s
    out.mem = s.mem.write32 (subWordBuffer s) (s.readReg32 .x23) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 4#64 ∧ out.regs = s.regs := by
  simp only [subWordBuffer] at writable
  simp [storeSubWord, subWordBuffer, runDecoded, Arm64.execInstWithSvc, Arm64.execStr, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.writeSized,
    Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.readReg32, BitVec.truncate_eq_setWidth, aligned, writable]

end Crypto.AES128CTR.ARM64
