import Models.BlsFpMulImage
import Proofs.KzgFrMul.RISCVCode

namespace Crypto.BlsFpMul.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.RISCV64 (Addr Reg)

def saved : List Reg := [8, 9, 18, 19, 20, 21, 22, 23, 24]
def argumentLanes : List Reg := [13, 14, 15, 16, 17, 8]
def accumulatorLanes : List Reg := [5, 6, 7, 28, 29, 30]

def entry : List Op :=
  [scalar (.addi 2 2 (-80)) 2] ++
  saved.zipIdx.map (fun (reg, index) => scalar (.store .double reg 2 (BitVec.ofNat 64 (8*index))) 2) ++
  [scalar (.load .double 13 11 0) 2, scalar (.load .double 14 11 8) 2,
   scalar (.load .double 15 11 16) 2, scalar (.load .double 16 11 24) 4,
   scalar (.load .double 17 11 32) 4, scalar (.load .double 8 11 40) 2,
   scalar (.auipc 23 45056) 4, scalar (.addi 23 23 1140) 4] ++
  (accumulatorLanes ++ [9]).map (fun reg => scalar (.addi reg 0 0) 2)

def accumulateTail (dst : Reg) : List Op :=
  [scalar (.add dst dst 20) 2, .sltu 20 dst 20,
   scalar (.add dst dst 22) 2, .sltu 22 dst 22, scalar (.add 22 22 20) 2, scalar (.add 22 22 21) 2]

def mac (dst src : Reg) : List Op := [.mul false 20 src 31, .mul true 21 src 31] ++ accumulateTail dst

def corrigend (dst : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 20 23 off) 4, .mul true 21 19 20, .mul false 20 19 20] ++ accumulateTail dst

def product : List Op :=
  [scalar (.addi 22 0 0) 2] ++
  (accumulatorLanes.zip argumentLanes).flatMap (fun (dst, src) => mac dst src) ++
  [scalar (.add 9 9 22) 2, .sltu 18 9 22]

def reduction : List Op :=
  [scalar (.load .double 19 23 48) 4, .mul false 19 5 19, scalar (.addi 22 0 0) 2] ++
  accumulatorLanes.zipIdx.flatMap (fun (dst, i) => corrigend dst (BitVec.ofNat 64 (8*i))) ++
  [scalar (.add 9 9 22) 2, .sltu 20 9 22, scalar (.add 18 18 20) 2,
   scalar (.add 5 0 6) 2, scalar (.add 6 0 7) 2, scalar (.add 7 0 28) 2,
   scalar (.add 28 0 29) 2, scalar (.add 29 0 30) 2, scalar (.add 30 0 9) 2, scalar (.add 9 0 18) 2]

def round (off : Addr) : List Op := [scalar (.load .double 31 12 off) 4] ++ product ++ reduction

def subtractWord (dst src : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 21 23 off) 4, .sltu 22 src 21, .core (.core (.sub dst src 21)),
   .sltu 24 dst 20, .core (.core (.sub dst dst 20)), scalar (.or 20 22 24) 4]

def pickWord (dst candidate : Reg) : List Op :=
  [scalar (.xor 22 candidate dst) 4, scalar (.and 22 22 21) 4, scalar (.xor dst dst 22) 4]

def exit : List Op :=
  [scalar (.addi 20 0 0) 2] ++
  (argumentLanes.zip accumulatorLanes).zipIdx.flatMap
    (fun ((dst, src), index) => subtractWord dst src (BitVec.ofNat 64 (8*index))) ++
  [.sltu 21 9 20, scalar (.addi 21 21 (-1)) 2] ++
  (accumulatorLanes.zip argumentLanes).flatMap (fun (dst, src) => pickWord dst src) ++
  accumulatorLanes.zipIdx.map (fun (reg, index) => scalar (.store .double reg 10 (BitVec.ofNat 64 (8*index))) 4) ++
  saved.zipIdx.map (fun (reg, index) => scalar (.load .double reg 2 (BitVec.ofNat 64 (8*index))) 2) ++
  [scalar (.addi 2 2 80) 2, scalar .ret 2]

def code : List Op := entry ++ round 0 ++ round 8 ++ round 16 ++ round 24 ++ round 32 ++ round 40 ++ exit

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem exact : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFpMul.RISCV64
