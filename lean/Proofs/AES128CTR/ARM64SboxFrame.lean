import Proofs.AES128CTR.ARM64SboxIO
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (run_append reserveLocals reserve_locals releaseLocals release_locals)

def sboxFrameSize : BitVec 12 := 288#12

private def saveSboxRegs : List Arm64.Instr :=
  [.stp .W64 .x19 .x20 (.Offset .sp 256), .stp .W64 .x21 .x22 (.Offset .sp 272)]

def restoreSboxRegs : List Arm64.Instr :=
  [.ldp .W64 false .x21 .x22 (.Offset .sp 272), .ldp .W64 false .x19 .x20 (.Offset .sp 256)]

def sboxEnter : List Arm64.Instr :=
  [Crypto.Poly1305.ARM64.subImm .sp .sp sboxFrameSize] ++ saveSboxRegs

def sboxClearStatus : Arm64.Instr := .moveWide .W64 .MOVZ .x0 0 0

def sboxLeave : List Arm64.Instr :=
  sboxClearStatus :: restoreSboxRegs ++ [Crypto.Poly1305.ARM64.addImm .sp .sp sboxFrameSize, .ret .lr]

set_option maxRecDepth 4096 in
theorem sbox_frame_bound :
    (sboxInstructions.take 3).mapM decodeChunk = some sboxEnter ∧
      ((sboxInstructions.drop (0x608 / 4)).take 5).mapM decodeChunk = some sboxLeave := by
  decide +kernel

def sboxSavedRegister (i : Nat) : Arm64.Reg := sboxRegister (19 + i)

def sboxSavedBase (sp : BitVec 64) : BitVec 64 := sp + 256#64

set_option maxRecDepth 4096 in
theorem sbox_enter_effect (s : Arm64.State)
    (aligned : (s.sp - 288#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 4, s.mem.canWrite
      (sboxSavedBase (s.sp - 288#64) + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded sboxEnter s
    out.mem = writeWords s.mem (sboxSavedBase (s.sp - 288#64)) (fun i => s.readReg64 (sboxSavedRegister i)) 4 ∧
      out.sp = s.sp - 288#64 ∧ out.spAligned = true ∧ out.status = s.status ∧
      out.pc = s.pc + 12#64 ∧ sboxBuffer out = sboxBuffer s ∧ out.readReg64 .lr = s.readReg64 .lr := by
  have d0 := writes 0; have d1 := writes 1; have d2 := writes 2; have d3 := writes 3
  simp [sboxSavedBase, BitVec.add_assoc] at d0 d1 d2 d3
  rw [sboxEnter, run_append]
  have allocation : runDecoded [Crypto.Poly1305.ARM64.subImm .sp .sp sboxFrameSize] s =
      reserveLocals s sboxFrameSize := reserve_locals s sboxFrameSize
  rw [allocation]
  simp (config := {decide := true}) [saveSboxRegs, runDecoded, reserveLocals, sboxFrameSize,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.writeSized, Arm64.State.spAligned,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.readReg64,
    sboxSavedBase, sboxSavedRegister, sboxRegister, sboxBuffer, writeWords, BitVec.add_assoc,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
    d0, d1, d2, d3, aligned]

set_option maxRecDepth 4096 in
theorem sbox_leave_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (reads : ∀ i : Fin 4, s.mem.canRead (sboxSavedBase s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded sboxLeave s
    out.mem = s.mem ∧ out.sp = s.sp + 288#64 ∧ out.status = s.status ∧ out.pc = s.readReg64 .lr ∧
      (∀ i : Fin 4, out.readReg64 (sboxSavedRegister i.val) =
        s.mem.read64 (sboxSavedBase s.sp + BitVec.ofNat 64 (8 * i.val))) := by
  have d0 := reads 0; have d1 := reads 1; have d2 := reads 2; have d3 := reads 3
  simp [sboxSavedBase, BitVec.add_assoc] at d0 d1 d2 d3
  change ((s.sp &&& 15#64) == 0#64) = true at aligned
  have deallocation (c : Arm64.State) :
      runDecoded [Crypto.Poly1305.ARM64.addImm .sp .sp sboxFrameSize, .ret .lr] c =
        (releaseLocals c sboxFrameSize).setPC (c.readReg64 .lr) := by
    change runDecoded [.ret .lr] (Crypto.ChaCha20.ARM64.execute
      (Crypto.Poly1305.ARM64.addImm .sp .sp sboxFrameSize) c) = _
    rw [release_locals]
    rfl
  rw [sboxLeave, show (sboxClearStatus :: restoreSboxRegs) = [sboxClearStatus] ++ restoreSboxRegs by rfl,
    run_append, run_append, deallocation]
  simp (config := {decide := true}) [sboxClearStatus, restoreSboxRegs, runDecoded, releaseLocals, sboxFrameSize, Arm64.execMoveWide, Arm64.State.readReg, Arm64.Reg.x0,
    Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.State.spAligned,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.State.readReg64, sboxSavedBase, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
    BitVec.add_assoc, d0, d1, d2, d3, aligned]
  refine ⟨rfl, ?_⟩
  intro i
  fin_cases i <;> simp (config := {decide := true}) [sboxSavedRegister, sboxRegister,
    Arm64.RegFile.write, Arm64.RegFile.read, BitVec.add_assoc]

end Crypto.AES128CTR.ARM64
