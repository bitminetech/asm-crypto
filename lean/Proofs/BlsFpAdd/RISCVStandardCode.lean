import Models.BlsFpAddStandardImage
import Proofs.BlsFpSub.RISCVEffects

namespace Crypto.BlsFpAdd.RISCV64.Standard

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.RISCV64 (Reg CPU)

def riscvModulusOffset : Nat := Crypto.BlsFpAdd.StandardImage.riscvModulusOffset - 8

def addPair (r : Reg) (off : Int) (loadWidth : Nat) : List Op :=
  [scalar (.load .double r 11 off) loadWidth,
   scalar (.load .double 6 12 off) 4,
   scalar (.add r r 6) 2,
   .sltu 28 r 6,
   scalar (.add r r 7) 2,
   .sltu 7 r 7,
   scalar (.or 7 7 28) 4]

def adds : List Op :=
  [scalar (.addi 7 0 0) 2] ++ addPair 13 0 2 ++ addPair 14 8 2 ++ addPair 15 16 2 ++
    addPair 16 24 4 ++ addPair 17 32 4 ++ addPair 5 40 4

def locate : List Op :=
  [scalar (.auipc 11 0) 4, scalar (.addi 11 11 340) 4, scalar (.addi 29 0 0) 2]

def borrowFrom (r : Reg) (off : Int) : List Op :=
  [scalar (.load .double 6 11 off) 4,
   .sltu 28 r 6,
   .core (.core (.sub 30 r 6)),
   .sltu 30 30 29,
   scalar (.or 29 28 30) 4]

def borrows : List Op :=
  borrowFrom 13 0 ++ borrowFrom 14 8 ++ borrowFrom 15 16 ++
    borrowFrom 16 24 ++ borrowFrom 17 32 ++ borrowFrom 5 40

def planMask : List Op :=
  [scalar (.or 7 7 29) 4, .core (.core (.sub 7 0 7)), scalar (.addi 29 0 0) 2]

def subtractMasked (r : Reg) (off : Int) : List Op :=
  [scalar (.load .double 6 11 off) 4,
   scalar (.and 6 6 7) 4,
   .sltu 28 r 6,
   .core (.core (.sub r r 6)),
   .sltu 30 r 29,
   .core (.core (.sub r r 29)),
   scalar (.or 29 28 30) 4]

def correction : List Op :=
  subtractMasked 13 0 ++ subtractMasked 14 8 ++ subtractMasked 15 16 ++
    subtractMasked 16 24 ++ subtractMasked 17 32 ++ subtractMasked 5 40

def stores := (Crypto.BlsFpSub.RISCV64.stores.take 6) ++ [scalar (.addi 10 0 0) 2, scalar .ret 2]

abbrev FpOp := Crypto.AES128CTR.RISCV64.Op

abbrev invertBorrow : FpOp := .xorImmediate 29 29 1

def code : List FpOp :=
  (adds ++ locate ++ borrows).map .core ++ [invertBorrow] ++
    (planMask ++ correction ++ stores).map .core

set_option maxRecDepth 8192 in
theorem exact_code : (Crypto.BlsFpAdd.StandardImage.riscvInstructions.drop 4).mapM Crypto.AES128CTR.RISCV64.decodeChunk = some code := by decide +kernel

end Crypto.BlsFpAdd.RISCV64.Standard
