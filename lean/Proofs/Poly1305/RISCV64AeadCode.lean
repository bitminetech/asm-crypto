import Proofs.Poly1305.RISCV64AeadGatePath

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access)

def moveReg (dst src : Reg) : Op := scalar (.add dst 0#5 src) 2
def loadImmediate (dst : Reg) (value : Word) (width : Nat := 2) : Op :=
  scalar (.addi dst 0#5 value) width

def aeadBlockArgs : List Op :=
  [moveReg 10#5 9#5, loadImmediate 11#5 0#64, moveReg 12#5 18#5, moveReg 13#5 2#5]

def aeadInitArgs : List Op := [scalar (.addi 11#5 2#5 64#64) 2, moveReg 10#5 2#5]

def sealCipherArgs : List Op :=
  [scalar (.addi 23#5 21#5 24#64) 4, moveReg 10#5 9#5, moveReg 11#5 18#5, loadImmediate 12#5 1#64,
   scalar (.load .double 13#5 19#5 8#64) 4, scalar (.add 13#5 13#5 19#5) 2,
   moveReg 14#5 23#5, moveReg 15#5 22#5]

def openCipherRecord : List Op :=
  [scalar (.load .double 23#5 19#5 8#64) 4, scalar (.add 23#5 23#5 19#5) 2]

def openCipherArgs : List Op :=
  [moveReg 10#5 9#5, moveReg 11#5 18#5, loadImmediate 12#5 1#64,
   moveReg 13#5 23#5, scalar (.addi 14#5 21#5 24#64) 4, moveReg 15#5 22#5]

def aeadControlArgs : List Op :=
  [scalar (.store .double 12#5 2#5 0#64) 2, scalar (.store .double 13#5 2#5 8#64) 2, moveReg 12#5 2#5]

def aeadAadArgs : List Op :=
  [scalar (.addi 10#5 2#5 64#64) 2, scalar (.load .double 11#5 20#5 8#64) 4,
   scalar (.add 11#5 11#5 20#5) 2, scalar (.load .double 12#5 20#5 16#64) 4, loadImmediate 13#5 1#64] ++ aeadControlArgs

def aeadDataArgs : List Op :=
  [scalar (.addi 10#5 2#5 64#64) 2, moveReg 11#5 23#5, moveReg 12#5 22#5, loadImmediate 13#5 1#64] ++ aeadControlArgs

def aeadLengthsArgs : List Op :=
  [scalar (.load .double 5#5 20#5 16#64) 4, scalar (.store .double 5#5 2#5 128#64) 2,
   scalar (.store .double 22#5 2#5 136#64) 2, scalar (.addi 10#5 2#5 64#64) 2,
   scalar (.addi 11#5 2#5 128#64) 2, loadImmediate 12#5 16#64, loadImmediate 13#5 1#64] ++ aeadControlArgs

def aeadEmitArgs : List Op :=
  [scalar (.addi 10#5 2#5 64#64) 2, scalar (.addi 11#5 2#5 144#64) 2]

def sealTagStart : List Op := [scalar (.add 6#5 23#5 22#5) 4, loadImmediate 7#5 0#64]
def openTagStart : List Op := sealTagStart ++ [loadImmediate 30#5 0#64]

def sealTagByte : List Op :=
  [scalar (.add 28#5 2#5 7#5) 4, scalar (.load .byte 28#5 28#5 144#64) 4,
   scalar (.add 29#5 6#5 7#5) 4, scalar (.store .byte 28#5 29#5 0#64) 4,
   scalar (.addi 7#5 7#5 1#64) 2, loadImmediate 28#5 16#64,
   scalar (.branch .ltu 7#5 28#5 (-20#64)) 4]

def openTagByte : List Op :=
  [scalar (.add 28#5 2#5 7#5) 4, scalar (.load .byte 28#5 28#5 144#64) 4,
   scalar (.add 29#5 6#5 7#5) 4, scalar (.load .byte 29#5 29#5 0#64) 4,
   scalar (.xor 28#5 28#5 29#5) 4, scalar (.or 30#5 30#5 28#5) 4,
   scalar (.addi 7#5 7#5 1#64) 2, loadImmediate 28#5 16#64,
   scalar (.branch .ltu 7#5 28#5 (-28#64)) 4]

def openTagBranch : List Op :=
  [loadImmediate 10#5 6#64, scalar (.branch .ne 30#5 0#5 34#64) 4]

def sealHeader : List Op :=
  [loadImmediate 5#5 24#64, scalar (.store .double 5#5 21#5 8#64) 4,
   scalar (.addi 5#5 22#5 16#64) 4, scalar (.store .double 5#5 21#5 16#64) 4,
   loadImmediate 10#5 0#64]

def openHeader : List Op :=
  [loadImmediate 5#5 24#64, scalar (.store .double 5#5 21#5 8#64) 4,
   scalar (.store .double 22#5 21#5 16#64) 4, loadImmediate 10#5 0#64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem fragments_checked :
    checkFragment encryptInstructions 0x40 aeadBlockArgs = true ∧
    checkFragment decryptInstructions 0x4a aeadBlockArgs = true ∧
    checkFragment encryptInstructions 0x4c aeadInitArgs = true ∧
    checkFragment decryptInstructions 0x56 aeadInitArgs = true ∧
    checkFragment encryptInstructions 0x54 sealCipherArgs = true ∧
    checkFragment decryptInstructions 0x5e openCipherRecord = true ∧
    checkFragment decryptInstructions 0xde openCipherArgs = true ∧
    checkFragment encryptInstructions 0x6c aeadAadArgs = true ∧
    checkFragment decryptInstructions 0x64 aeadAadArgs = true ∧
    checkFragment encryptInstructions 0x84 aeadDataArgs = true ∧
    checkFragment decryptInstructions 0x7c aeadDataArgs = true ∧
    checkFragment encryptInstructions 0x96 aeadLengthsArgs = true ∧
    checkFragment decryptInstructions 0x8e aeadLengthsArgs = true ∧
    checkFragment encryptInstructions 0xb0 aeadEmitArgs = true ∧
    checkFragment decryptInstructions 0xa8 aeadEmitArgs = true ∧
    checkFragment encryptInstructions 0xb8 sealTagStart = true ∧
    checkFragment decryptInstructions 0xb0 openTagStart = true ∧
    checkFragment encryptInstructions 0xbe sealTagByte = true ∧
    checkFragment decryptInstructions 0xb8 openTagByte = true ∧
    checkFragment decryptInstructions 0xd8 openTagBranch = true ∧
    checkFragment encryptInstructions 0xd6 sealHeader = true ∧
    checkFragment decryptInstructions 0xf0 openHeader = true := by decide +kernel

theorem aead_block_args_effect (s : CPU) :
    let out := execute aeadBlockArgs s
    out.pc = s.pc + 8#64 ∧ out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.reg 10#5 = s.reg 9#5 ∧ out.reg 11#5 = 0#64 ∧
    out.reg 12#5 = s.reg 18#5 ∧ out.reg 13#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [aeadBlockArgs, moveReg, loadImmediate, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    BitVec.add_assoc]
  exact Crypto.RISCV64.reg_zero s

theorem aead_init_args_effect (s : CPU) :
    let out := execute aeadInitArgs s
    out.pc = s.pc + 4#64 ∧ out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.reg 11#5 = s.reg 2#5 + 64#64 ∧ out.reg 10#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [aeadInitArgs, moveReg, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    BitVec.add_assoc]

end Crypto.Poly1305.RISCV64
