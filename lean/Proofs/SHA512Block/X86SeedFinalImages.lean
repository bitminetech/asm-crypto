import Proofs.SHA512Block.X86SeedWrapperImages
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)

def finalImage := Crypto.SHA512SeedImage.X86_64.final

def atBase (r : GPR) (off : Val := 0#64) : Operand := .mem {base := some r, disp := off}
def bufferIndex : Operand := .mem {base := some .r12, index := some .rcx}

def finalSaveCode := callerEnter 8#64 4
def finalMarkerCode : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
    ⟨.lea .q .r12 {base := some .rbx, disp := 72#64}, 4⟩, ⟨.mov .q (.reg .rcx) (atBase .rbx 64), 4⟩,
    ⟨.bin .and .q (.reg .rcx) (.imm 127#64), 4⟩,
    ⟨.mov .b bufferIndex (.imm (-128#64)), 5⟩, ⟨.un .inc .q (.reg .rcx), 3⟩]
def finalZeroTest : List Instr :=
  [⟨.bin .cmp .q (.reg .rcx) (.imm 128#64), 7⟩, ⟨.jcc .ae 10#64, 2⟩]
def finalZeroByte : List Instr :=
  [⟨.mov .b bufferIndex (.imm 0#64), 5⟩, ⟨.un .inc .q (.reg .rcx), 3⟩,
    ⟨.jmp (.rel (-19#64)), 2⟩]
def finalOnlyOneBlock : List Instr :=
  [⟨.mov .q (.reg .rcx) (atBase .rbx 64), 4⟩,
    ⟨.bin .and .q (.reg .rcx) (.imm 127#64), 4⟩,
    ⟨.bin .cmp .q (.reg .rcx) (.imm 112#64), 4⟩, ⟨.jcc .b 36#64, 2⟩]
def finalLengthCode : List Instr :=
  [⟨.mov .q (.reg .rax) (atBase .rbx 64), 4⟩, ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩,
    ⟨.shift .shr .q (.reg .rdx) (.imm8 61#8), 4⟩, ⟨.shift .shl .q (.reg .rax) (.imm8 3#8), 4⟩,
    ⟨.bswap .q .rdx, 3⟩, ⟨.bswap .q .rax, 3⟩,
    ⟨.mov .q (atBase .r12 112) (.reg .rdx), 5⟩, ⟨.mov .q (atBase .r12 120) (.reg .rax), 5⟩]
def finalCompressArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩,
    ⟨.mov .d (.reg .rdx) (.imm 1#64), 5⟩]
def finalCompressCall : Instr := ⟨.call (.rel 116#64), 5⟩
def finalDigestWord (j : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (atBase .rbx (BitVec.ofNat 64 (8*j))), if j = 0 then 3 else 4⟩,
    ⟨.bswap .q .rax, 3⟩,
    ⟨.mov .q (atBase .rbp (BitVec.ofNat 64 (8*j))) (.reg .rax), 4⟩]
def finalEmitCode := (List.range 8).flatMap finalDigestWord
def finalRestoreCode := [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩] ++ returnCode 8#64 4

set_option maxRecDepth 8192 in
theorem finalPath_decodes :
    (finalImage.take 7).mapM seedDecode = some finalSaveCode ∧
    ((finalImage.drop 7).take 7).mapM seedDecode = some finalMarkerCode ∧
    ((finalImage.drop 14).take 2).mapM seedDecode = some finalZeroTest ∧
    ((finalImage.drop 16).take 3).mapM seedDecode = some finalZeroByte ∧
    ((finalImage.drop 19).take 4).mapM seedDecode = some finalOnlyOneBlock ∧
    ((finalImage.drop 32).take 8).mapM seedDecode = some finalLengthCode ∧
    ((finalImage.drop 40).take 4).mapM seedDecode = some (finalCompressArgs ++ [finalCompressCall]) ∧
    ((finalImage.drop 44).take 24).mapM seedDecode = some finalEmitCode ∧
    (finalImage.drop 68).mapM seedDecode = some finalRestoreCode := by decide +kernel

end Crypto.SHA512Block.X86_64
