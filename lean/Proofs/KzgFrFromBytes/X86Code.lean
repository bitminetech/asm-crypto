import Models.KzgFrFromBytesImage
import Proofs.KzgFrFromDigest.X86Code
import Proofs.KzgFrSub.X86Code

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord move immediate)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Kzg.FrFromDigest.X86_64 (prologue decodeWord)

def loadPrefix : List Instr := prologue ++ [move .rbx .rdi] ++
  decodeWord 24 0 4 4 ++ decodeWord 16 8 4 5 ++ decodeWord 8 16 4 5 ++ decodeWord 0 24 3 5

def compareWord (op : BinKind) (limb site loadWidth : Nat) : List Instr :=
  [loadWord .rax .rsp (BitVec.ofNat 64 limb) loadWidth,
   ⟨.bin op .q (.reg .rax) (.mem { ripRel := true, disp := BitVec.ofNat 64 (x86R2Offset - 72 + limb - (site + 7)) }), 7⟩]

def compareLimbs : List Instr :=
  compareWord .sub 0 67 4 ++ compareWord .sbb 8 79 5 ++ compareWord .sbb 16 91 5 ++ compareWord .sbb 24 103 5

def beforeTest : List Instr := loadPrefix ++ compareLimbs

def test : Instr := ⟨.jcc .ae (BitVec.ofNat 64 (x86RejectOffset - (x86CompareOffset + 2))), 2⟩

def validSetup : List Instr :=
  [move .rdi .rbx, ⟨.lea .q .rsi (fromReg .rsp), 4⟩,
   ⟨.lea .q .rdx {ripRel := true, disp := BitVec.ofNat 64 (x86R2Offset - x86CallOffset)}, 7⟩]

def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86FrMulDelta - (x86CallOffset + 5)))), 5⟩

def tail (status : Val) : List Instr := immediate .rax status :: returnCode 40 4

def program : List Instr := beforeTest ++ [test] ++ validSetup ++ [call] ++ tail 0 ++ tail 10

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.X25519.Add.X86_64.decodeChunk bytes).or (Crypto.Kzg.FrSub.X86_64.decodeChunk bytes)

theorem exact_program : x86Instructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrFromBytes.X86_64
