import Proofs.AES128CTR.ARM64ExpandPrefix

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Keccak256.ARM64 (decodeChunk)

def roundConstantCode : List Arm64.Instr :=
  [.ldr .W32 .W32 false .x23 (.Offset .sp 176#64),
    .ldr .W32 .B8 false .x9 (.PostIndex .x22 1#64),
    .logicalShift .W32 .EOR .x23 .x23 .x9 .LSL 0]

theorem round_constant_code_bound :
    ((expandInstructions.drop (0x80 / 4)).take 3).mapM decodeChunk = some roundConstantCode := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem round_constant_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (data : s.mem.canRead (s.sp + 176#64) 4 = true) (rcon : s.mem.canRead (s.readReg64 .x22) 1 = true) :
    let out := runDecoded roundConstantCode s
    out.readReg32 .x23 = s.mem.read32 (s.sp + 176#64) ^^^ (s.mem.read8 (s.readReg64 .x22)).zeroExtend 32 ∧
      out.readReg64 .x22 = s.readReg64 .x22 + 1#64 ∧ out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.readReg64 .x20 = s.readReg64 .x20 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.pc = s.pc + 12#64 := by
  change s.mem.canRead (s.regs.regs 22#5) 1 = true at rcon
  simp (config := {decide := true}) [roundConstantCode, runDecoded, Arm64.execInstWithSvc, Arm64.execLdr,
    Arm64.evalLogical, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.readReg32, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
    Arm64.shiftVal, Arm64.shift32, BitVec.truncate_eq_setWidth, data, rcon, aligned, BitVec.add_assoc]

theorem expand_constant_word (s : Arm64.State) (aligned : s.spAligned = true)
    (data : s.mem.canRead (s.sp + 176#64) 4 = true) (rcon : s.mem.canRead (s.readReg64 .x22) 1 = true)
    (round : Fin 10) (word : BitVec 32)
    (substituted : s.mem.read32 (s.sp + 176#64) = subWord32 (word.rotateRight 8))
    (literal : some (UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x22))) = ARM64.literals[72 + round.val]?) :
    let out := runDecoded roundConstantCode s
    out.readReg32 .x23 = subWord32 (word.rotateRight 8) ^^^
      (Nat.repeat EthLib.Cryptography.Aes.xtimes round.val 1).toBitVec.zeroExtend 32 := by
  have bound := (roundConstant_bound round).1
  have byte : s.mem.read8 (s.readReg64 .x22) = (Nat.repeat EthLib.Cryptography.Aes.xtimes round.val 1).toBitVec :=
    congrArg UInt8.toBitVec (Option.some.inj (literal.trans bound))
  dsimp only
  rw [(round_constant_effect s aligned data rcon).1, substituted, byte]

end Crypto.AES128CTR.ARM64
