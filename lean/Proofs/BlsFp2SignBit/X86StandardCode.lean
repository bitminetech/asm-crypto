import Models.BlsFp2SignBitStandardImage
import Proofs.BlsFpSignBit.X86StandardCode
import Proofs.ModularAdd.X86Decode

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86
open Crypto.Poly1305.X86_64 (move loadWord saveWord)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode)
open Crypto.ChaCha20.X86_64 (fromReg)

def beforeFirst : List Instr :=
  saveSlots.map (fun (reg, length) => ⟨.push .q (.reg reg), length⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩,
     move .rbx .rsi, move .rbp .rdi,
     ⟨.lea .q .rdi (fromReg .rbp), 4⟩,
     ⟨.lea .q .rsi (fromReg .rsp), 4⟩]

def firstCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86SignDelta - 33))), 5⟩

def beforeSecond : List Instr :=
  [loadWord .r12 .rsp 0 4, ⟨.lea .q .rdi (fromReg .rbp 48), 4⟩, ⟨.lea .q .rsi (fromReg .rsp), 4⟩]

def secondCall : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86SignDelta - 50))), 5⟩

def foldWord : List Instr :=
  [⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx)), 3⟩,
   ⟨.lea .q .rcx (fromReg .rcx 8), 4⟩]

def selectSign : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbp 48), 4⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++
  (List.replicate 6 foldWord).flatten ++
  [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   loadWord .rax .rsp 0 4,
   ⟨.cmov .e .q .rax (.reg .r12), 4⟩, saveWord .rbx 0 .rax 3]

def program : List Instr :=
  beforeFirst ++ [firstCall] ++ beforeSecond ++ [secondCall] ++ selectSign ++ [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++ returnCode 8 4

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x49, 0x0f, 0x44, 0xc4] then some ⟨.cmov .e .q .rax (.reg .r12), 4⟩
  else if bytes = #[0x48, 0x0b, 0x01] then some (foldWord[0]!)
  else Crypto.Kzg.FrMul.X86_64.decodeChunk bytes

set_option maxRecDepth 12000 in
theorem exact_program :
    x86Instructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFp2SignBit.X86_64.StandardCall
