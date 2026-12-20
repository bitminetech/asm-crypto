import Proofs.KzgBatchImages.Entry
import Proofs.BlsFp12Conjugate.ARMCode

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BatchImages.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (frameMem saveCode enteredState enter_code)

def save : Wrapper → List Instr
  | .blob => callerEnter 80
  | .cell => callerEnter 144
  | .recover => saveCode 96#64

def copies := [move .x19 .x0, move .x20 .x1, move .x21 .x2, move .x22 .x3, move .x23 .x4, move .x24 .x5]

def captureArgs : Wrapper → List Instr
  | .blob => [move .x19 .x0, move .x23 .x4, move .x24 .x5, .ldr .W64 .X64 false .x25 (.Offset .x1 16)]
  | .cell => copies ++ [move .x25 .x6, .ldr .W64 .X64 false .x26 (.Offset .x20 16)]
  | .recover => copies

def startCode (w : Wrapper) := save w ++ captureArgs w

theorem start_image :
    (KzgVerifyBlobKzgProofBatch.Image.arm64Instructions.take 12).mapM decodeChunk = some (startCode .blob) ∧
    (KzgVerifyCellKzgProofBatch.Image.arm64Instructions.take 16).mapM decodeChunk = some (startCode .cell) ∧
    (KzgRecoverCellsAndKzgProofs.Image.arm64Instructions.take 13).mapM decodeChunk = some (startCode .recover) := by
  decide +kernel

def stackBytes : Wrapper → BitVec 64
  | .blob => 176
  | .cell => 240
  | .recover => 96

def guardPC : Wrapper → BitVec 64
  | .blob => 48
  | .cell => 64
  | .recover => 52

def listCount (s : State) := (frameMem s 96).read64 (s.readReg64 .x1 + 16)

def arguments (s t : State) : Wrapper → Prop
  | .blob => t.readReg64 .x25 = listCount s
  | .cell => t.readReg64 .x20 = s.readReg64 .x1 ∧ t.readReg64 .x21 = s.readReg64 .x2 ∧
      t.readReg64 .x22 = s.readReg64 .x3 ∧ t.readReg64 .x25 = s.readReg64 .x6 ∧
      t.readReg64 .x26 = listCount s
  | .recover => t.readReg64 .x20 = s.readReg64 .x1 ∧ t.readReg64 .x21 = s.readReg64 .x2 ∧
      t.readReg64 .x22 = s.readReg64 .x3

theorem start_effect (w : Wrapper) (s : State) (align : s.spAligned = true)
    (aligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (read : w ≠ .recover → (frameMem s 96).canRead (s.readReg64 .x1 + 16) 8 = true) :
    let t := runDecoded (startCode w) s
    t.status = s.status ∧ t.pc = s.pc + guardPC w ∧ t.sp = s.sp - stackBytes w ∧
      t.mem = frameMem s 96 ∧ t.readReg64 .x19 = s.readReg64 .x0 ∧
      t.readReg64 .x23 = s.readReg64 .x4 ∧ t.readReg64 .x24 = s.readReg64 .x5 ∧ arguments s t w := by
  dsimp only [startCode]
  rw [run_append]
  cases w
  case' blob =>
    rw [save, enter_caller _ _ align aligned write]
    specialize read (by intro h; cases h)
  case' cell =>
    rw [save, enter_caller _ _ align aligned write]
    specialize read (by intro h; cases h)
  case' recover => rw [save, enter_code _ _ align aligned write]
  all_goals
    simp (config := {decide := true}) [captureArgs, copies, runDecoded, move, execInstWithSvc,
      execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.writeReg, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, State.advancePC, State.setPC, State.setMem,
      reserveLocals, enteredState, arguments, listCount, guardPC, stackBytes, execLdr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
      BitVec.add_assoc, BitVec.sub_sub] at read ⊢
  all_goals simp [read]

#print axioms start_image
#print axioms start_effect
end Crypto.Kzg.BatchImages.ARM64
