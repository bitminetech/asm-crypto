import Proofs.Secp256k1Sign.ARMLow
import Proofs.Secp256k1Sign.Serialize

namespace Crypto.Secp256k1.Sign.ARM64.SeedWrite
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow operations checkedFlow)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.Secp256k1.PublicKey.ARM64 (outputWord)

set_option maxRecDepth 22000
set_option maxHeartbeats 4300000

def emit : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp 153 false,
   .dataProc1 .W64 .REV .x13 .x12, .dataProc1 .W64 .REV .x14 .x11,
   .stp .W64 .x13 .x14 (.Offset .x15 0),
   .dataProc1 .W64 .REV .x13 .x10, .dataProc1 .W64 .REV .x14 .x9,
   .stp .W64 .x13 .x14 (.Offset .x15 16)]

theorem emit_bytes (os) : span os 54 7 = emit := by cases os <;> decide +kernel

def target (s : State) := s.sp + 153#64

structure Written (s t : State) : Prop where
  memory : t.mem = writeWords s.mem (target s) (outputWord (limbs s)) 4
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + 28#64
  key : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x21 = s.readReg64 .x21
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18

theorem emit_effect (s : State) (w : WriteBlock s.mem (target s)) :
    Written s (runDecoded (emit) s) := by
  obtain ⟨a,b,c,d⟩ := w
  simp (config := {decide := true}) [target, BitVec.add_assoc]
    at a b c d
  constructor <;> simp (config := {decide := true}) [emit, runDecoded, execInstWithSvc,
      execAddSubImm, evalAddSub, addWithCarry64_add, execStp, execDataProc1, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem, State.advancePC,
      RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15,
      writeWords, outputWord, limbs, target, canWrite_write64, a, b, c, d, BitVec.add_assoc]

theorem emit_output (s : State) (w : WriteBlock s.mem (target s)) :
    Emitted s.mem (runDecoded (emit) s).mem (target s) (limbs s) := by
  rw [(emit_effect s w).memory]
  exact emitted_words _ _ _

theorem emit_public {s t : State} (same : PublicRegisters [] s t)
    (vs : s.status = .Running) (vt : t.status = .Running)
    (ws : WriteBlock s.mem (target s)) (wt : WriteBlock t.mem (target t)) :
    decodedEvents (emit) s = decodedEvents (emit) t := by
  let plan := fixedRegisters [15] (emit)
  have shape : operations plan = emit := by rfl
  have ok : checkedFlow [] plan = true := by decide +kernel
  have noFlags : needsFlags (operations plan) = false := by rfl
  have ls := (emit_effect s ws).live.trans vs
  have lt := (emit_effect t wt).live.trans vt
  have both := paired_flow plan same (by simp [noFlags]) ok (shape.symm ▸ ls) (shape.symm ▸ lt)
  rw [shape] at both
  exact both.1

end Crypto.Secp256k1.Sign.ARM64.SeedWrite
