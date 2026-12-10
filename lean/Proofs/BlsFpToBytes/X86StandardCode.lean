import Models.BlsFpToBytesStandardImage
import Proofs.BlsFpCanonical.X86StandardCode

namespace Crypto.BlsFpToBytes.X86_64.StandardCall

open X86
open Crypto.BlsFpToBytes.Standard
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord saveWord move)
open Crypto.HMACSHA256.X86_64 (returnCode)

def beforeCall : List Instr := Crypto.BlsFpCanonical.X86_64.StandardCall.prologue ++
  [move .rbx .rsi, ⟨.lea .q .rsi (fromReg .rsp), 4⟩]

def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86CanonicalDelta - (x86CallOffset + 5)))), 5⟩

def encodeLimb (index : Nat) : List Instr :=
  [loadWord .rax .rsp (BitVec.ofNat 64 (8 * index)) (if index = 0 then 4 else 5),
   ⟨.bswap .q .rax, 3⟩,
   saveWord .rbx (BitVec.ofNat 64 (8 * (5 - index))) .rax (if index = 5 then 3 else 4)]

def encodeCode : List Instr := (List.range 6).flatMap encodeLimb
def mark : Instr := ⟨.bin .and .d (.reg .rax) (.imm 0), 3⟩
def afterCall : List Instr := encodeCode ++ [mark] ++ returnCode 56 4
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Instr.len).sum = x86CallOffset := by decide +kernel

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x83, 0xe0, 0x00] then some mark
  else Crypto.X25519.Add.X86_64.decodeChunk bytes

theorem exact_program : x86Instructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpToBytes.X86_64.StandardCall
