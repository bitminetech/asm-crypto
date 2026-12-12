import Models.KzgBlobToPolyImage
import Proofs.KzgBitReversal.X86Code
import Proofs.HMACSHA256.X86Return

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode)
open Crypto.Poly1305.X86_64 (move)

def parserBase (base : Val) := base + BitVec.ofInt 64 x86ParserDelta

def countLoad : Instr := ⟨.mov .q (.reg .r12) (.mem {base := some .rsi}), 3⟩

def enter : List Instr :=
  (saveSlots.map fun (reg, len) => ⟨.push .q (.reg reg), len⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩, move .rbx .rdx, move .rbp .rdi, countLoad,
     ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩]

def testIndex : List Instr := [⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩, ⟨.jcc .ae 30#64, 2⟩]

def scaleIndex : Instr := ⟨.shift .shl .q (.reg .rdi) (.imm8 5), 4⟩

def operands : List Instr :=
  [move .rdi .r13, scaleIndex,
   ⟨.lea .q .rsi {base := some .rbx, index := some .rdi}, 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .rbp), 3⟩]

def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86ParserDelta - (x86ParserCall + 5)))), 5⟩

def testStatus : List Instr := [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, ⟨.jcc .ne 11#64, 2⟩]

def increment : List Instr :=
  [⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩, ⟨.jmp (.rel (-35#64)), 2⟩]

def success : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
def leave : List Instr := returnCode 8#64 4

def code : List Instr :=
  enter ++ testIndex ++ operands ++ [call] ++ testStatus ++ increment ++ [success] ++ leave

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  Crypto.KzgBitReversal.X86_64.decodeChunk bytes

theorem exact_code : x86Instructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.Kzg.BlobToPoly.X86_64
