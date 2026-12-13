import Models.BlsFp6MulVStandardImage
import Proofs.BlsFp6MulV.ARMCode
import Proofs.BlsFp6MulV.RISCVCode
import Proofs.BlsFp6MulV.X86Code

namespace Crypto.BlsFp6MulVStandard

open Image

set_option maxRecDepth 16000

namespace ARM64

open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter callerLeave)
open Crypto.BlsFp6MulV.ARM64 (highArgs middleArgs lowArgs copy)

def prepare : List Arm64.Instr :=
  callerEnter 96 ++ [move .x19 .x1, move .x20 .x0, addImm .x0 .x20 192, addImm .x1 .sp 0]

def branch : Arm64.Instr := .bl (BitVec.ofInt 64 (arm64CalleeDelta - arm64CallOffset))

def code : List Arm64.Instr :=
  prepare ++ [branch] ++ highArgs ++ copy ++ middleArgs ++ copy ++ lowArgs ++ copy ++ callerLeave 96

theorem exact_code :
    arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by decide +kernel

end ARM64

namespace RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)
open Crypto.BlsFp6MulV.RISCV64 (highArgs middleArgs lowArgs)

def prepare : List Op := (callerEnter 96 ++
  [scalar (.add 9 0 11) 2, scalar (.add 18 0 10) 2, scalar (.addi 10 18 192) 4,
   scalar (.add 11 0 2) 2]).map .core

def branch : Op := .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvCalleeDelta - riscvCallOffset)))))

def code : List Op :=
  prepare ++ [branch] ++ highArgs ++ copyLoop ++ middleArgs ++ copyLoop ++ lowArgs ++ copyLoop ++
    (callerLeave 96).map .core

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end RISCV64

namespace X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsFp6MulV.X86_64 (highArgs middleArgs lowArgs)

def prepare : List Instr := callerEnter 104#64 4 ++
  [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩,
    ⟨.lea .q .rdi (fromReg .rbp 192), 7⟩, ⟨.lea .q .rsi (fromReg .rsp 0), 4⟩]

def branch (accelerated : Bool) : Instr :=
  let delta := if accelerated then x86ShaCalleeDelta else x86CalleeDelta
  ⟨.call (.rel (BitVec.ofInt 64 (delta - x86CallOffset - 5))), 5⟩

def copyWord : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem (fromReg .rcx 0)), 3⟩, ⟨.mov .q (.mem (fromReg .rdx 0)) (.reg .r8), 3⟩,
    ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩, ⟨.lea .q .rdx (fromReg .rdx 8), 4⟩]

def copy : List Instr := (List.replicate 12 copyWord).flatten

def code (accelerated : Bool) : List Instr :=
  prepare ++ [branch accelerated] ++ highArgs ++ copy ++ middleArgs ++ copy ++ lowArgs ++ copy ++
    returnCode 104#64 4

theorem exact_code (accelerated : Bool) :
    (if accelerated then x86ShaInstructions else x86Instructions).mapM
      Crypto.AES128CTR.X86_64.decodeChunk = some (code accelerated) := by cases accelerated <;> decide +kernel

end X86_64

end Crypto.BlsFp6MulVStandard
