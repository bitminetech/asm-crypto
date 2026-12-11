import Models.KzgFrFromDigestImage
import Proofs.X25519Add.Decode
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86AeadCode

namespace Crypto.Kzg.FrFromDigest.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode)

def prologue : List Instr := saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩) ++
  [⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩]

def decodeWord (source target loadWidth storeWidth : Nat) (sourceReg : GPR := .rsi) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg sourceReg (BitVec.ofNat 64 source))), loadWidth⟩,
   ⟨.bswap .q .rax, 3⟩, saveWord .rsp (BitVec.ofNat 64 target) .rax storeWidth]

def moveDestination : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩

def prepareOperands : List Instr :=
  decodeWord 24 0 4 4 .rdi ++ decodeWord 16 8 4 5 .rdi ++ decodeWord 8 16 4 5 .rdi ++ decodeWord 0 24 3 5 .rdi ++
  [moveDestination, ⟨.lea .q .rdi (fromReg .rsp), 4⟩,
   ⟨.lea .q .rsi { ripRel := true, disp := BitVec.ofNat 64 (x86R2Offset - x86CallOffset) }, 7⟩]

def beforeCall : List Instr := prologue ++ prepareOperands
def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86FrMulDelta - (x86CallOffset + 5)))), 5⟩
def afterCall : List Instr := returnCode 40 4
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Instr.len).sum = x86CallOffset := by decide +kernel

theorem exact_program : x86Instructions.mapM Crypto.X25519.Add.X86_64.decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrFromDigest.X86_64
