import Models.KzgDomainImage
import Proofs.KzgRootsOfUnity.RISCVCode

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.RootsOfUnity.RISCV64 (Op move scalar nearCall)
open Crypto.Kzg.FrInverse.RISCV64 (frame epilogue)

def rootsBase (base : Addr) := base + BitVec.ofInt 64 riscvRootsDelta
def reversalBase (base : Addr) := base + BitVec.ofInt 64 riscvReversalDelta

def rootsCall := nearCall riscvRootsDelta riscvRootsCall
def reversalCall := nearCall riscvReversalDelta riscvReversalCall

def sizeArg : Op := scalar (.addi 11 0 4096#64) 2
def strideArg : Op := scalar (.addi 12 0 32#64) 4

def prepareRoots := (frame 0).map Op.core ++ [move 9 10, sizeArg]
def prepareReversal := [move 10 9, sizeArg, strideArg]
def finishCode := (epilogue 0).map Op.core

def instructions : List Op := prepareRoots ++ [rootsCall] ++ prepareReversal ++ [reversalCall] ++ finishCode

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0x85, 0x65] then some sizeArg
  else Crypto.Kzg.RootsOfUnity.RISCV64.decodeChunk bytes

def projection (decoded : Nat × LeanRV64D.instruction) : Option Op :=
  match decoded with
  | (2, .C_LUI (1#6, .Regidx 11#5)) => some sizeArg
  | _ => Crypto.Kzg.RootsOfUnity.RISCV64.projection decoded

def decoded := decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions
def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.Domain.RISCV64
