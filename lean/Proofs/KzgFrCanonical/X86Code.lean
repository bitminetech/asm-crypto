import Models.KzgFrCanonicalImage
import Proofs.X25519Add.Decode
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86AeadCode

namespace Crypto.Kzg.FrCanonical.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode)

def prologue : List Instr := saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩) ++
  [⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩]

def placeOne : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   saveWord .rsp 8 .rax 5, saveWord .rsp 16 .rax 5, saveWord .rsp 24 .rax 5,
   ⟨.bin .add .d (.reg .rax) (.imm 1), 3⟩, saveWord .rsp 0 .rax 4,
   ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
   ⟨.lea .q .rsi (fromReg .rsp), 4⟩]

def beforeCall : List Instr := prologue ++ placeOne
def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86FrMulDelta - (x86CallOffset + 5)))), 5⟩
def afterCall : List Instr := returnCode 40 4
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Instr.len).sum = x86CallOffset := by decide +kernel

theorem exact_program : x86Instructions.mapM Crypto.X25519.Add.X86_64.decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrCanonical.X86_64
