import Models.KzgInterpolateImage
import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Proofs.KzgFrInverse.RISCVReturn

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.RISCV64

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

def prepareRoots := (frame 0).map Op.core ++ [move 9 10, move 19 11, move 18 12, move 11 18] ++
  inputPointer 10 riscvRootsOrderDelta 36

def prepareReversal := [move 10 9] ++ inputPointer 11 riscvReversalOrderDelta 50 ++
  inputPointer 12 riscvReversalStrideDelta 58

def fftBase (base : Addr) := inputAddress base riscvFftDelta
def fftCall := nearCall riscvFftDelta riscvFftCall

def prepareFft := [move 10 9] ++ inputPointer 11 riscvReversalOrderDelta 72 ++
  [move 12 18] ++ inputPointer 13 riscvInverseDelta 82

def invertBase (base : Addr) := inputAddress base riscvInvertDelta
def invertCall := nearCall riscvInvertDelta riscvInvertCall
def offset (dest : Reg) := [scalar (.addi 5 0 1) 2, scalar (.slli 5 5 11) 2, scalar (.add dest 18 5) 4]
def prepareInvert := [move 10 19] ++ offset 11
def shiftBase (base : Addr) := inputAddress base riscvShiftDelta
def shiftCall := nearCall riscvShiftDelta riscvShiftCall
def prepareShift := [move 10 9] ++ inputPointer 11 riscvReversalOrderDelta 110 ++ offset 12

def finishCode := (epilogue 0).map Op.core

def instructions : List Op := prepareRoots ++ [rootsCall] ++ prepareReversal ++ [reversalCall] ++ prepareFft ++ [fftCall] ++
    prepareInvert ++ [invertCall] ++ prepareShift ++ [shiftCall] ++ finishCode

def decoded := decodeSequence Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Op.width
  (byteLength riscvInstructions) 0 riscvInstructions

def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.Interpolate.RISCV64
