import Proofs.BlsG1Neg.X86Code
import Models.BlsG2NegImage
import Proofs.X25519Add.Decode
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return
import Proofs.Poly1305.X86AeadCode

namespace Crypto.BlsG2Neg.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.HMACSHA256.X86_64 (saveCode returnCode)

abbrev move := Crypto.BlsG1Neg.X86_64.move
abbrev address := Crypto.BlsG1Neg.X86_64.address
abbrev copyWord := Crypto.BlsG1Neg.X86_64.copyWord

def copyCoordinate (off : Val) (sourceLength targetLength : Nat) : List Instr :=
  [address .rcx .rbp off sourceLength, address .rdx .rbx off targetLength] ++
    (List.replicate 12 copyWord).flatten

def entry : List Instr := saveCode .key ++ [move .rbx .rdi, move .rbp .rsi]
def arguments : List Instr := [address .rdi .rbx 96 4, address .rsi .rbp 96 4]
def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86Fp2NegDelta - (x86CallOffset + 5)))), 5⟩
def beforeCall : List Instr := entry ++ copyCoordinate 0 4 3 ++ copyCoordinate 192 7 7 ++ arguments
def afterCall : List Instr := returnCode 8 4
def program : List Instr := beforeCall ++ [call] ++ afterCall

theorem call_offset : (beforeCall.map Instr.len).sum = x86CallOffset := by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_program : x86Instructions.mapM Crypto.X25519.Add.X86_64.decodeChunk = some program := by
  decide +kernel

end Crypto.BlsG2Neg.X86_64
