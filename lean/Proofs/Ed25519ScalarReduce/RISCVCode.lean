import Models.Ed25519ScalarReduceImage
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.ScalarReduce.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (Reg Addr)

def image := ScalarReduceImage.RISCV64.instructions

def modulusDelta : Addr := 0x1428
def mulDelta : Addr := 0xc0
def addDelta : Addr := 0x550

def move (dst src : Reg) := scalar (.add dst 0 src) 2
def addr (dst src : Reg) (offset : Addr) (width : Nat) :=
  scalar (.addi dst src offset) width

def jump (delta : Addr) : Op := .core (.core (.jal 1 delta))

def copyWord (index : Nat) : List Op :=
  let offset := BitVec.ofNat 64 (8 * index)
  [scalar (.load .double 5 10 offset) 4, scalar (.store .double 5 2 offset) 2]

def setup : List Op :=
  callerEnter 128 ++ [move 8 11, scalar (.auipc 9 4096) 4, addr 9 9 (modulusDelta - 4126) 4] ++
    (List.range 8).flatMap copyWord

def mulLowerArgs : List Op := [move 10 2, addr 11 9 72 4, move 12 9, addr 13 2 64 2]
def mulUpperArgs : List Op := [addr 10 2 32 2, addr 11 9 104 4, move 12 9, addr 13 2 96 2]
def addArgs : List Op := [move 10 2, addr 11 2 64 2, addr 12 2 96 2, move 13 9]

def finalArgs : List Op :=
  [addr 5 0 1 2, scalar (.store .double 5 2 32) 2, scalar (.store .double 0 2 40) 2,
    scalar (.store .double 0 2 48) 2, scalar (.store .double 0 2 56) 2,
    move 10 2, addr 11 2 32 2, move 12 9, move 13 8]

def release : List Op := addr 10 0 0 2 :: callerLeave 128

def code : List Op :=
  setup ++ mulLowerArgs ++ [jump (mulDelta - 96)] ++
    mulUpperArgs ++ [jump (mulDelta - 110)] ++
    addArgs ++ [jump (addDelta - 122)] ++
    finalArgs ++ [jump (mulDelta - 144)] ++ release

theorem exact_code : image.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 8192 in
theorem call_sites :
    decodeAt image 96 = some (jump (mulDelta - 96)) ∧
    decodeAt image 110 = some (jump (mulDelta - 110)) ∧
    decodeAt image 122 = some (jump (addDelta - 122)) ∧
    decodeAt image 144 = some (jump (mulDelta - 144)) := by decide +kernel

end Crypto.Ed25519.ScalarReduce.RISCV64
