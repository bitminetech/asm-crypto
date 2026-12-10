import Models.BlsFpCanonicalStandardImage
import Proofs.X25519Add.Decode
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86
open Crypto.BlsFpCanonical.Standard
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode)

def prologue : List Instr := saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩) ++
  [⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩]

def storeLiteral (off value : Val) (width : Nat) : Instr :=
  ⟨.mov .q (.mem (fromReg .rsp off)) (.imm value), width⟩

def moveOutput : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩
def addressOfLiteral : Instr := ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩

def placeOne : List Instr :=
  [storeLiteral 0 1 8, storeLiteral 8 0 9, storeLiteral 16 0 9,
   storeLiteral 24 0 9, storeLiteral 32 0 9, storeLiteral 40 0 9,
   moveOutput, addressOfLiteral]

def beforeCall : List Instr := prologue ++ placeOne
def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86MulDelta - (x86CallOffset + 5)))), 5⟩
def afterCall : List Instr := returnCode 56 4
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Instr.len).sum = x86CallOffset := by decide +kernel

theorem exact_program : x86Instructions.mapM Crypto.X25519.Add.X86_64.decodeChunk = some program := by
  decide +kernel

def adxCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86ADXMulDelta - (x86ADXCallOffset + 5)))), 5⟩
def adxProgram : List Instr := beforeCall ++ [adxCall] ++ afterCall

theorem adx_call_offset : (beforeCall.map Instr.len).sum = x86ADXCallOffset := by decide +kernel

theorem adx_exact_program : x86ADXInstructions.mapM Crypto.X25519.Add.X86_64.decodeChunk = some adxProgram := by
  decide +kernel

end Crypto.BlsFpCanonical.X86_64.StandardCall
