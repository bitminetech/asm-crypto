import Models.BlsFpFromBytes64Image
import Proofs.X25519Add.RISCV64Program

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def saved : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def capture : List Op :=
  scalar (.addi 2 2 (-256#64)) 2 ::
    (saved.zipIdx.map fun (r, i) => scalar (.store .double r 2 (BitVec.ofNat 64 (144 + 8 * i))) 2) ++
    [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2]

def loadLimb (index : Nat) : List Op :=
  let off := 56 - 8 * index
  scalar (.load .byte 5 18 (BitVec.ofNat 64 off)) 4 ::
    ((List.range 7).flatMap fun i =>
      [scalar (.slli 5 5 8) 2, scalar (.load .byte 6 18 (BitVec.ofNat 64 (off + i + 1))) 4,
        scalar (.or 5 5 6) 4]) ++
    [scalar (.store .double 5 2 (BitVec.ofNat 64 (8 * index))) 2]

def loadInput : List Op := (List.range 8).flatMap loadLimb

def zeroSetup : List Op := [scalar (.addi 30 2 64) 4, scalar (.addi 7 0 4) 2]

def zeroBody : List Op :=
  [scalar (.store .double 0 30 0) 4, scalar (.addi 30 30 8) 2,
   scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-8#64)) 4]

def lowArguments : List Op :=
  [scalar (.auipc 12 28672) 4, scalar (.addi 12 12 (-10#64)) 4, scalar (.addi 12 12 104) 4,
   scalar (.addi 10 2 96) 2, scalar (.add 11 0 2) 2]

def highArguments : List Op :=
  [scalar (.auipc 12 32768) 4, scalar (.addi 12 12 (-1542#64)) 4,
   scalar (.add 10 0 2) 2, scalar (.addi 11 2 48) 2]

def addArguments : List Op :=
  [scalar (.add 10 0 9) 2, scalar (.addi 11 2 96) 2, scalar (.add 12 0 2) 2]

def callAt (delta : Int) (site : Nat) : Op :=
  .core (.core (.jal 1 (BitVec.ofInt 64 (delta - site))))

def leave : List Op :=
  (saved.zipIdx.map fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (144 + 8 * i))) 2) ++
    [scalar (.addi 2 2 256) 2, scalar .ret 2]

def code : List Op :=
  capture ++ loadInput ++ zeroSetup ++ zeroBody ++ lowArguments ++ [callAt riscvMulDelta 674] ++
    highArguments ++ [callAt riscvMulDelta 690] ++ addArguments ++ [callAt riscvAddDelta 700] ++ leave

set_option maxRecDepth 12000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFpFromBytes64.RISCV64
