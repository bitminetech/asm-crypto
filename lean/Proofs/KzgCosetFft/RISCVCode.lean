import Models.KzgCosetFftImage
import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Proofs.KzgFrInverse.RISCVReturn

set_option autoImplicit false

namespace Crypto.Kzg.CosetFft.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op move scalar nearCall)
open Crypto.Kzg.FrInverse.RISCV64 (frame epilogue)

def inputAddress (base : Addr) (delta : Int) := base + BitVec.ofInt 64 delta
def inputPointer (r : Reg) (delta : Int) (site : Nat) : List Op :=
  let disp := delta - site
  let hi := ((disp + 2048) / 4096) * 4096
  [scalar (.auipc r (BitVec.ofInt 64 hi)) 4, scalar (.addi r r (BitVec.ofInt 64 (disp - hi))) 4]

def shiftBase (base : Addr) := inputAddress base riscvShiftDelta
def fftBase (base : Addr) := inputAddress base riscvFftDelta

def enterCode := (frame 0).map Op.core ++
  [move 9 10, move 18 11, move 19 12, move 20 13, scalar (.load .double 5 13 0) 4]
def branch := scalar (.branch .ne 5 0 30) 4
def firstShift := inputPointer 12 riscvForwardFactor 44
def secondFft := [move 10 9, move 11 18, move 12 19, move 13 20]
def skip := scalar (.jump 22) 2
def secondShift := [move 10 9, move 11 18] ++ inputPointer 12 riscvInverseFactor 78
def finishCode := (epilogue 0).map Op.core

def instructions : List Op := enterCode ++ [branch] ++ firstShift ++ [nearCall riscvShiftDelta 52] ++
  secondFft ++ [nearCall riscvFftDelta 64, skip, nearCall riscvFftDelta 70] ++
  secondShift ++ [nearCall riscvShiftDelta 86] ++ finishCode

def decoded := decodeSequence Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Op.width
  (byteLength riscvInstructions) 0 riscvInstructions

def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.CosetFft.RISCV64
