import Proofs.Secp256k1Sign.ARMLow
import Proofs.Secp256k1Sign.Serialize

namespace Crypto.Secp256k1.Sign.ARM64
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

def emit (second : Bool) : List Instr :=
  let r := if second then Reg.x15 else Reg.x21
  (if second then [.addSubImm .W64 .ADD .x15 .x21 32 false] else []) ++
  [.dataProc1 .W64 .REV .x13 .x12, .dataProc1 .W64 .REV .x14 .x11,
   .stp .W64 .x13 .x14 (.Offset r 0),
   .dataProc1 .W64 .REV .x13 .x10, .dataProc1 .W64 .REV .x14 .x9,
   .stp .W64 .x13 .x14 (.Offset r 16)]

theorem emit_bytes (os) :
    span os 331 6 = emit false ∧ span os 354 7 = emit true := by cases os <;> decide +kernel

def target (second : Bool) (s : State) :=
  if second then s.readReg64 .x21 + 32#64 else s.readReg64 .x21

structure Written (second : Bool) (s t : State) : Prop where
  memory : t.mem = writeWords s.mem (target second s) (outputWord (limbs s)) 4
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + (if second then 28#64 else 24#64)
  output : t.readReg64 .x21 = s.readReg64 .x21
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18

theorem emit_effect (second : Bool) (s : State) (w : WriteBlock s.mem (target second s)) :
    Written second s (runDecoded (emit second) s) := by
  obtain ⟨a,b,c,d⟩ := w
  cases second <;>
    simp (config := {decide := true}) [target, State.readReg64, RegFile.read, BitVec.add_assoc]
      at a b c d <;>
    constructor <;> simp (config := {decide := true}) [emit, runDecoded, execInstWithSvc,
      execAddSubImm, evalAddSub, addWithCarry64_add, execStp, execDataProc1, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.writeSized,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem, State.advancePC,
      RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x21,
      writeWords, outputWord, limbs, target, canWrite_write64, a, b, c, d, BitVec.add_assoc]

theorem emit_output (second : Bool) (s : State) (w : WriteBlock s.mem (target second s)) :
    Emitted s.mem (runDecoded (emit second) s).mem (target second s) (limbs s) := by
  rw [(emit_effect second s w).memory]
  exact emitted_words _ _ _

theorem emit_public (second : Bool) {s t : State} (same : PublicRegisters [21] s t)
    (vs : s.status = .Running) (vt : t.status = .Running)
    (ws : WriteBlock s.mem (target second s)) (wt : WriteBlock t.mem (target second t)) :
    decodedEvents (emit second) s = decodedEvents (emit second) t := by
  let plan := fixedRegisters (if second then [21,15] else [21]) (emit second)
  have shape : operations plan = emit second := by cases second <;> rfl
  have ok : checkedFlow [21] plan = true := by cases second <;> decide +kernel
  have noFlags : needsFlags (operations plan) = false := by cases second <;> rfl
  have ls := (emit_effect second s ws).live.trans vs
  have lt := (emit_effect second t wt).live.trans vt
  have both := paired_flow plan same (by simp [noFlags]) ok (shape.symm ▸ ls) (shape.symm ▸ lt)
  rw [shape] at both
  exact both.1

end Crypto.Secp256k1.Sign.ARM64
