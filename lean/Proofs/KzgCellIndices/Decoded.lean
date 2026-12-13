import Models.KzgCellIndicesImage
import Proofs.Keccak256.ARM64Code
import Proofs.ChaCha20.X86Code
import Models.RISCV64SHA256Decode

namespace Crypto.KzgCellIndices.ARM64

def code : List Arm64.Instr :=
  [.cbz .W64 false .x1 24,
   .ldr .W64 .X64 false .x9 (.PostIndex .x0 8),
   .addSubImm .W64 .SUBS .xzr .x9 128 false,
   .bCond .CS 20,
   .addSubImm .W64 .SUBS .x1 .x1 1 false,
   .bCond .NE (-16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 16 0,
   .ret .lr]

theorem exact_decode :
    instructions.tail.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.KzgCellIndices.ARM64

namespace Crypto.KzgCellIndices.X86_64

open X86

def code : List Instr :=
  [⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩,
   ⟨.jcc .e 19, 2⟩,
   ⟨.bin .cmp .q (.mem { base := some .rdi }) (.imm 128), 7⟩,
   ⟨.jcc .ae 16, 2⟩,
   ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩,
   ⟨.bin .sub .q (.reg .rsi) (.imm 1), 4⟩,
   ⟨.jcc .ne (-19), 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 0), 5⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 16), 5⟩,
   ⟨.ret, 1⟩]

theorem exact_decode :
    instructions.tail.mapM Crypto.ChaCha20.X86_64.decodeChunk = some code := by
  decide +kernel

end Crypto.KzgCellIndices.X86_64

namespace Crypto.KzgCellIndices.RISCV64

open Crypto.RISCV64

def code : List Instruction :=
  [⟨.branch .eq 11 0 20, 2⟩,
   ⟨.addi 6 0 128, 4⟩,
   ⟨.load .double 5 10 0, 4⟩,
   ⟨.branch .geu 5 6 14, 4⟩,
   ⟨.addi 10 10 8, 2⟩,
   ⟨.addi 11 11 (-1), 2⟩,
   ⟨.branch .ne 11 0 (-12), 2⟩,
   ⟨.addi 10 0 0, 2⟩,
   ⟨.ret, 2⟩,
   ⟨.addi 10 0 16, 2⟩,
   ⟨.ret, 2⟩]

def decodeChunk (bytes : Array UInt8) : Option Instruction :=
  decodeBytes (fun i => bytes[i]!.toBitVec) 0 bytes.size

theorem exact_decode : instructions.tail.mapM decodeChunk = some code := by
  decide +kernel

end Crypto.KzgCellIndices.RISCV64
