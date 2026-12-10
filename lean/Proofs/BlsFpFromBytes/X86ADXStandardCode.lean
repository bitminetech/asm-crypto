import Models.BlsFpFromBytesStandardAcceleratedImage
import Proofs.KzgFrFromDigest.X86Code
import Proofs.BlsFpSub.X86Code

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

open X86
open Crypto.BlsFpFromBytes.StandardAccelerated
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord move immediate)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode)
def decodeWord (source target loadWidth storeWidth : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rdi (BitVec.ofNat 64 source))), loadWidth⟩,
   ⟨.bswap .q .rax, 3⟩, Crypto.Poly1305.X86_64.saveWord .rsp (BitVec.ofNat 64 target) .rax storeWidth]

def prologue : List Instr := saveSlots.map (fun (reg, len) => ⟨.push .q (.reg reg), len⟩) ++
  [⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩]

def loadPrefix : List Instr := prologue ++ [move .rbx .rsi] ++
  decodeWord 40 0 4 4 ++ decodeWord 32 8 4 5 ++ decodeWord 24 16 4 5 ++
  decodeWord 16 24 4 5 ++ decodeWord 8 32 4 5 ++ decodeWord 0 40 3 5

def compareWord (op : BinKind) (limb site loadWidth : Nat) : List Instr :=
  [loadWord .rax .rsp (BitVec.ofNat 64 limb) loadWidth,
   ⟨.bin op .q (.reg .rax) (.mem { ripRel := true, disp := BitVec.ofNat 64 (x86PoolDelta + limb - (site + 7)) }), 7⟩]

def compareLimbs : List Instr :=
  compareWord .sub 0 91 4 ++ compareWord .sbb 8 103 5 ++ compareWord .sbb 16 115 5 ++
  compareWord .sbb 24 127 5 ++ compareWord .sbb 32 139 5 ++ compareWord .sbb 40 151 5

def beforeTest : List Instr := loadPrefix ++ compareLimbs
def testOffset : Nat := 158
def rejectOffset : Nat := 199
def test : Instr := ⟨.jcc .ae (BitVec.ofNat 64 (rejectOffset - (testOffset + 2))), 2⟩

def validSetup : List Instr :=
  [⟨.lea .q .rdi (fromReg .rsp), 4⟩,
   ⟨.lea .q .rsi {ripRel := true, disp := BitVec.ofNat 64 (x86PoolDelta + 104 - (x86CallOffset - 3))}, 7⟩,
   move .rdx .rbx]

def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86MulDelta - (x86CallOffset + 5)))), 5⟩
def tail (status : Val) : List Instr := immediate .rax status :: returnCode 56 4
def program : List Instr := beforeTest ++ [test] ++ validSetup ++ [call] ++ tail 0 ++ tail 10

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.X25519.Add.X86_64.decodeChunk bytes).or (Crypto.BlsFpSub.X86_64.decodeChunk bytes)

theorem exact_program : x86Instructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpFromBytes.StandardADXX86_64
