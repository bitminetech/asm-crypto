import Models.KzgFrToBytesImage
import Proofs.KzgFrCanonical.X86Code

namespace Crypto.Kzg.FrToBytes.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord saveWord move)
open Crypto.HMACSHA256.X86_64 (returnCode)

def beforeCall : List Instr := Crypto.Kzg.FrCanonical.X86_64.prologue ++
  [move .rbx .rdi, ⟨.lea .q .rdi (fromReg .rsp), 4⟩]

def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86CanonicalDelta - (x86CallOffset + 5)))), 5⟩

def encodeLimb (index : Nat) : List Instr :=
  [loadWord .rax .rsp (BitVec.ofNat 64 (8 * index)) (if index = 0 then 4 else 5),
   ⟨.bswap .q .rax, 3⟩,
   saveWord .rbx (BitVec.ofNat 64 (8 * (3 - index))) .rax (if index = 3 then 3 else 4)]

def encodeCode : List Instr := (List.range 4).flatMap encodeLimb
def afterCall : List Instr := encodeCode ++ returnCode 40 4
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Instr.len).sum = x86CallOffset := by decide +kernel

theorem exact_program : x86Instructions.mapM Crypto.X25519.Add.X86_64.decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrToBytes.X86_64
