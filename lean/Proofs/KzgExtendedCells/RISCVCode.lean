import Models.KzgExtendedCellsImage
import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Proofs.KzgFrInverse.RISCVReturn

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ExtendedCells.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op move scalar nearCall)
open Crypto.Kzg.FrInverse.RISCV64 (frame epilogue)

def inputAddress (base : Addr) (delta : Int) := base + BitVec.ofInt 64 delta
def rootsBase (base : Addr) := inputAddress base riscvRootsDelta
def reversalBase (base : Addr) := inputAddress base riscvReversalDelta

def rootsCall := nearCall riscvRootsDelta riscvRootsCall
def reversalCall := nearCall riscvReversalDelta riscvReversalCall

def inputPointer (r : Reg) (delta : Int) (site : Nat) : List Op :=
  let disp := delta - site
  let hi := ((disp + 2048) / 4096) * 4096
  [scalar (.auipc r (BitVec.ofInt 64 hi)) 4, scalar (.addi r r (BitVec.ofInt 64 (disp - hi))) 4]

def enterCode := (frame 0).map Op.core ++
  [move 9 11, move 18 12, move 19 13, .core (.core (.core (.core (.core (.lui 14 131072))))),
   scalar (.add 14 14 11) 2, scalar (.addi 15 0 16384) 2]

def padCode := [scalar (.load .double 13 10 0) 2, scalar (.store .double 13 11 0) 2,
  scalar (.store .double 0 14 0) 4, scalar (.addi 10 10 8) 2, scalar (.addi 11 11 8) 2,
  scalar (.addi 14 14 8) 2, scalar (.addi 15 15 (-1#64)) 2]
def padBranch := scalar (.branch .ne 15 0 (-16#64)) 2

def prepareRoots := [move 10 18, move 11 10] ++ inputPointer 10 riscvRootsOrderDelta 64

def prepareReversal := [move 10 9] ++ inputPointer 11 riscvReversalOrderDelta 102 ++
  inputPointer 12 riscvReversalStrideDelta 110

def fftBase (base : Addr) := inputAddress base riscvFftDelta
def fftCall := nearCall riscvFftDelta riscvFftCall

def prepareFft := [move 10 9] ++ inputPointer 11 riscvReversalOrderDelta 78 ++
  [move 12 18] ++ inputPointer 13 riscvInverseDelta 88

def encodeBase (base : Addr) := inputAddress base riscvEncodeDelta
def encodeCall := nearCall riscvEncodeDelta riscvEncodeCall

def initEncode := [scalar (.addi 20 0 8192) 2]
def prepareEncode := [move 10 9, move 11 19]
def nextEncode := [scalar (.addi 9 9 32) 4, scalar (.addi 19 19 32) 4, scalar (.addi 20 20 (-1#64)) 2]
def encodeBranch := scalar (.branch .ne 20 0 (-18#64)) 4

def finishCode := (epilogue 0).map Op.core

def instructions := enterCode ++ padCode ++ [padBranch] ++ prepareRoots ++
  [rootsCall] ++ prepareFft ++ [fftCall] ++ prepareReversal ++ [reversalCall] ++
  initEncode ++ prepareEncode ++ [encodeCall] ++ nextEncode ++ [encodeBranch] ++ finishCode

def decoded := decodeSequence Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Op.width
  (byteLength riscvInstructions) 0 riscvInstructions

def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.ExtendedCells.RISCV64
