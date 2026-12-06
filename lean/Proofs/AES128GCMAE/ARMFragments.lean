import Proofs.AES128GCMAE.ARMCalls

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def addOffset (dst src : Reg) (n : BitVec 12) : Instr := .addSubImm .W64 .ADD dst src n false
def addRegisters (dst left right : Reg) : Instr := .addSubShift .W64 .ADD dst left right .LSL 0
def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0
def counterLiteral (n : BitVec 16) : Instr := .moveWide .W32 .MOVZ .x12 n 16
def zeroPair (off : BitVec 64) : Instr := .stp .W64 .xzr .xzr (.Offset .x9 off)

def zeroBlocks : List Instr :=
  [addOffset .x9 .sp 704#12, zeroPair 0#64, zeroPair 32#64, zeroPair 48#64]

def nonceBlocks : List Instr :=
  [.ldr .W64 .X64 false .x10 (.Offset .x20 0), .ldr .W32 .W32 false .x11 (.Offset .x20 8),
    counterLiteral 0x0100#16,
    .str .X64 .x10 (.Offset .x9 16), .str .W32 .x11 (.Offset .x9 24), .str .W32 .x12 (.Offset .x9 28)]

def dataCounter : List Instr :=
  [addOffset .x9 .sp 800#12, counterLiteral 0x0200#16,
    .str .X64 .x10 (.Offset .x9 0), .str .W32 .x11 (.Offset .x9 8), .str .W32 .x12 (.Offset .x9 12)]

def prepareEncryption : List Instr :=
  [addOffset .x9 .sp 768#12, zeroPair 0#64, addOffset .x0 .sp 0#12, addOffset .x1 .sp 704#12]

def setCiphertext : List Instr :=
  [addOffset .x25 .x23 24#12, addOffset .x0 .sp 0#12, addOffset .x1 .sp 800#12,
    .ldr .W64 .X64 false .x2 (.Offset .x21 8), addRegisters .x2 .x21 .x2,
    move .x3 .x25, move .x4 .x24, .moveWide .W64 .MOVZ .x5 1#16 0]

def setAssociated : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x22 8), addRegisters .x9 .x22 .x9,
    .ldr .W64 .X64 false .x10 (.Offset .x22 16),
    addOffset .x0 .sp 768#12, addOffset .x1 .sp 704#12, move .x2 .x9, move .x3 .x10]

def hashCiphertext : List Instr :=
  [addOffset .x0 .sp 768#12, addOffset .x1 .sp 704#12, move .x2 .x25, move .x3 .x24]

def hashLengths : List Instr :=
  [.ldr .W64 .X64 false .x11 (.Offset .x22 16),
    .bitfield .W64 .UBFM .x9 .x11 61 60, .bitfield .W64 .UBFM .x10 .x24 61 60,
    .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10, addOffset .x11 .sp 784#12,
    .stp .W64 .x9 .x10 (.Offset .x11 0), .moveWide .W64 .MOVZ .x10 16#16 0,
    addOffset .x0 .sp 768#12, addOffset .x1 .sp 704#12, move .x2 .x11, move .x3 .x10]

def writeResult : List Instr :=
  [addOffset .x11 .sp 768#12, .ldp .W64 false .x9 .x10 (.Offset .x11 0),
    addOffset .x11 .sp 720#12, .ldp .W64 false .x11 .x12 (.Offset .x11 0),
    .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0, .logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
    addRegisters .x11 .x25 .x24, .stp .W64 .x9 .x10 (.Offset .x11 0),
    .moveWide .W64 .MOVZ .x9 24#16 0, .str .X64 .x9 (.Offset .x23 8),
    addOffset .x9 .x24 16#12, .str .X64 .x9 (.Offset .x23 16), .moveWide .W64 .MOVZ .x0 0#16 0]

set_option maxRecDepth 9000 in
theorem fragment_layout :
    checkStraightLine (routineImage instructions) 0x5c zeroBlocks = true ∧
      checkStraightLine (routineImage instructions) 0x6c nonceBlocks = true ∧
      checkStraightLine (routineImage instructions) 0x84 dataCounter = true ∧
      checkStraightLine (routineImage instructions) 0x98 prepareEncryption = true ∧
      checkStraightLine (routineImage instructions) 0xac setCiphertext = true ∧
      checkStraightLine (routineImage instructions) 0xd0 setAssociated = true ∧
      checkStraightLine (routineImage instructions) 0xf0 hashCiphertext = true ∧
      checkStraightLine (routineImage instructions) 0x104 hashLengths = true ∧
      checkStraightLine (routineImage instructions) 0x138 writeResult = true := by
  decide +kernel

end Crypto.AES128GCMAE.ARM64
