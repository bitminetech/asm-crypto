import Models.P256ModMulImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.P256.ModMul.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.RISCV64 (Addr Reg)

def load (dst src : Reg) (off : Addr) (width : Nat := 2) : Op :=
  scalar (.load .double dst src off) width

def store (src dst : Reg) (off : Addr) (width : Nat := 2) : Op :=
  scalar (.store .double src dst off) width

def add (dst lhs rhs : Reg) : Op := scalar (.add dst lhs rhs) 2

def clear (dst : Reg) : Op := scalar (.addi dst 0 0) 2

def entry : List Op :=
  [scalar (.addi 2 2 (-32)) 2, store 8 2 0, store 9 2 8, store 18 2 16, store 19 2 24,
   load 14 11 0, load 15 11 8, load 16 11 16 4, load 17 11 24 4,
   clear 5, clear 6, clear 7, clear 28, clear 29]

def macCarry (dst : Reg) : List Op :=
  [add dst dst 9, .sltu 9 dst 9, add dst dst 19, .sltu 19 dst 19, add 19 19 9, add 19 19 18]

def productLimb (dst src : Reg) : List Op :=
  [.mul false 9 src 31, .mul true 18 src 31] ++ macCarry dst

def correctionLimb (dst : Reg) (off : Addr) : List Op :=
  [load 9 13 off, .mul true 18 8 9, .mul false 9 8 9] ++ macCarry dst

def product : List Op :=
  [clear 19] ++ productLimb 5 14 ++ productLimb 6 15 ++ productLimb 7 16 ++ productLimb 28 17

def extendProduct : List Op := [add 29 29 19, .sltu 30 29 19]

def factor : List Op := [load 8 13 32, .mul false 8 5 8]

def correction : List Op :=
  [clear 19] ++ correctionLimb 5 0 ++ correctionLimb 6 8 ++ correctionLimb 7 16 ++ correctionLimb 28 24

def extendCorrection : List Op := [add 29 29 19, .sltu 9 29 19, add 30 30 9]

def shiftLimb : List Op := [add 5 0 6, add 6 0 7, add 7 0 28, add 28 0 29, add 29 0 30]

def round (off : Addr) : List Op :=
  [load 31 12 off 4] ++ product ++ extendProduct ++ factor ++ correction ++ extendCorrection ++ shiftLimb

def subtractLimb (dst lhs : Reg) (off : Addr) (compressed : Bool) : List Op :=
  [load 8 13 off, .sltu 18 lhs 8, .core (.core (.sub dst lhs 8)),
   .sltu 19 dst 9, .core (.core (.sub dst dst 9 compressed)), scalar (.or 9 18 19) 4]

def subtract : List Op :=
  [clear 9] ++ subtractLimb 14 5 0 true ++ subtractLimb 15 6 8 true ++
   subtractLimb 16 7 16 false ++ subtractLimb 17 28 24 false

def pick (dst src : Reg) : List Op :=
  [scalar (.xor 19 src dst) 4, scalar (.and 19 19 18) 4, scalar (.xor dst dst 19) 4]

def select : List Op :=
  [.sltu 18 29 9, scalar (.addi 18 18 (-1)) 2] ++ pick 5 14 ++ pick 6 15 ++ pick 7 16 ++ pick 28 17

def writeResult : List Op := [store 5 10 0 4, store 6 10 8 4, store 7 10 16 4, store 28 10 24 4]

def restore : List Op :=
  [load 8 2 0, load 9 2 8, load 18 2 16, load 19 2 24, scalar (.addi 2 2 32) 2, scalar .ret 2]

def program : List Op :=
  entry ++ round 0 ++ round 8 ++ round 16 ++ round 24 ++ subtract ++ select ++ writeResult ++ restore

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem decoded : instructions.mapM decodeChunk = some program ∧ program.length = 395 := by
  decide +kernel

end Crypto.P256.ModMul.RISCV64
