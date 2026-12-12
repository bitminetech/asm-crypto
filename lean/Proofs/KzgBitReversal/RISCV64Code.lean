import Models.KzgBitReversalImage
import Proofs.X25519Add.RISCV64Program

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)

def zeroSize : Op := scalar (.branch .eq 12 0 98) 2

def setupLog : List Op := [scalar (.addi 5 0 0) 2, scalar (.add 6 0 11) 2]
def logStep : List Op :=
  [scalar (.srli 6 6 1) 4, scalar (.branch .eq 6 0 8) 4,
   scalar (.addi 5 5 1) 2, scalar (.jump (-10#64)) 2]
def setupIndex : List Op := [scalar (.add 13 0 5) 2, scalar (.addi 14 0 0) 2]
def setupReverse : List Op :=
  [scalar (.add 15 0 14) 2, scalar (.add 16 0 13) 2, scalar (.addi 17 0 0) 2]
def reverseStep : List Op :=
  [scalar (.branch .eq 16 0 20) 4, scalar (.slli 17 17 1) 2,
   scalar (.andi 6 15 1) 4, scalar (.or 17 17 6) 4,
   scalar (.srli 15 15 1) 2, scalar (.addi 16 16 (-1#64)) 2, scalar (.jump (-18#64)) 2]

def paired : Op := scalar (.branch .geu 14 17 44) 4
def addresses : List Op :=
  [.mul false 15 14 12, scalar (.add 15 15 10) 2,
   .mul false 16 17 12, scalar (.add 16 16 10) 2, scalar (.add 28 0 12) 2]
def exchange : List Op :=
  [scalar (.load .double 29 15 0) 4, scalar (.load .double 30 16 0) 4,
   scalar (.store .double 30 15 0) 4, scalar (.store .double 29 16 0) 4,
   scalar (.addi 15 15 8) 2, scalar (.addi 16 16 8) 2, scalar (.addi 28 28 (-8#64)) 2,
   scalar (.branch .ne 28 0 (-22#64)) 4]

def advance : List Op := [scalar (.addi 14 14 1) 2, scalar (.branch .ltu 14 11 (-72#64)) 4]

def prepareInputs : List Op :=
  [scalar (.load .double 11 11 0) 2, scalar (.load .double 12 12 0) 2]

def clearStatus : Op := scalar (.addi 10 0 0) 2
def returnOp : Op := scalar .ret 2
def finish : List Op := [clearStatus, returnOp]

def program : List Op := prepareInputs ++ [zeroSize] ++ setupLog ++ logStep ++ setupIndex ++ setupReverse ++
  reverseStep ++ [paired] ++ addresses ++ exchange ++ advance ++ finish

set_option maxRecDepth 8192 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.KzgBitReversal.RISCV64
