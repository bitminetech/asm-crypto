import Models.X25519MulStandardImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (Addr Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def clear (dst : Reg) : Op := scalar (.addi dst 0 0) 2

def add (dst src : Reg) : Op := scalar (.add dst dst src) 2

def move (dst src : Reg) : Op := scalar (.add dst 0 src) 2

def loadStack (dst : Reg) (off : Addr) : Op := scalar (.load .double dst 2 off) 2

def saveStack (src : Reg) (off : Addr) : Op := scalar (.store .double src 2 off) 2

def entry : List Op :=
  [scalar (.addi 2 2 (-64)) 2,
   scalar (.load .double 13 10 0) 2, scalar (.load .double 14 10 8) 2,
   scalar (.load .double 15 10 16) 2, scalar (.load .double 16 10 24) 4,
   scalar (.load .double 17 11 0) 4, scalar (.load .double 28 11 24) 4,
   scalar (.load .double 10 11 8) 2, scalar (.load .double 11 11 16) 2,
   clear 29, clear 30, clear 31]

def multiplyAccumulate (a b : Reg) : List Op :=
  [.mul false 5 a b, .mul true 6 a b, add 29 5, .sltu 7 29 5, add 6 7, add 30 6, .sltu 7 30 6, add 31 7]

def emitColumn (off : Addr) : List Op := [saveStack 29 off, move 29 30, move 30 31, clear 31]

def column (off : Addr) (products : List (Reg × Reg)) : List Op :=
  products.flatMap (fun (a,b) => multiplyAccumulate a b) ++ emitColumn off

def product : List Op :=
  column 0 [(13,17)] ++ column 8 [(13,10),(14,17)] ++ column 16 [(13,11),(14,10),(15,17)] ++
  column 24 [(13,28),(14,11),(15,10),(16,17)] ++ column 32 [(14,28),(15,11),(16,10)] ++
  column 40 [(15,28),(16,11)] ++ multiplyAccumulate 16 28 ++ [saveStack 29 48, saveStack 30 56]

def scaleColumn (d : Reg) (off : Addr) : List Op :=
  [loadStack 5 off, .mul false d 5 17, .mul true 6 5 17, add d 28, .sltu 28 d 28, add 28 6]

def scale : List Op :=
  [scalar (.addi 17 0 38) 4, loadStack 5 32, .mul false 13 5 17, .mul true 28 5 17] ++
  scaleColumn 14 40 ++ scaleColumn 15 48 ++ scaleColumn 16 56

def sumWord (d : Reg) (off : Addr) : List Op :=
  [loadStack 5 off, add d 5, .sltu 7 d 5, add d 29, .sltu 29 d 29, scalar (.or 29 29 7) 4]

def sumLow : List Op :=
  [clear 29] ++ sumWord 13 0 ++ sumWord 14 8 ++ sumWord 15 16 ++ sumWord 16 24 ++ [add 28 29]

def foldTop : List Op :=
  [.mul false 28 28 17, add 13 28, .sltu 5 13 28, add 14 5, .sltu 5 14 5,
   add 15 5, .sltu 5 15 5, add 16 5, .sltu 5 16 5]

def foldLast : List Op := [.mul false 5 5 17, add 13 5]

def stores : List Op :=
  [scalar (.store .double 13 12 0) 2, scalar (.store .double 14 12 8) 2,
   scalar (.store .double 15 12 16) 2, scalar (.store .double 16 12 24) 4]

def exit : List Op := [scalar (.addi 2 2 64) 2, clear 10, scalar .ret 2]

def program : List Op := entry ++ product ++ scale ++ sumLow ++ foldTop ++ foldLast ++ stores ++ exit

set_option maxRecDepth 32768 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.X25519.Mul.Standard.RISCV64
