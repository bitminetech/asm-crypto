import Models.KzgCosetFftImage
import Proofs.KzgFft.ARMLinked
import Proofs.KzgShiftVals.ARMEqual
import Proofs.KzgBitReversal.ARM64Equal

set_option autoImplicit false

namespace Crypto.Kzg.CosetFft.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def inputAddress (base : Word) (delta : Int) : Word := base + BitVec.ofInt 64 delta

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def fftBase (base : Word) := inputAddress base arm64FftDelta
def shiftBase (base : Word) := inputAddress base arm64ShiftDelta
def call (delta : Int) (site : Nat) : Instr := .bl (BitVec.ofInt 64 (delta - site))

def enterCode : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x20 .x1, mov .x21 .x2, mov .x22 .x3,
    .ldr .W64 .X64 false .x9 (.Offset .x3 0)]

def branch : Instr := .cbz .W64 true .x9 36
def firstShift : List Instr := [inputPointer .x2 arm64ForwardFactor 52]
def secondFft : List Instr := [mov .x0 .x19, mov .x1 .x20, mov .x2 .x21, mov .x3 .x22]
def skip : Instr := .b 24
def secondShift : List Instr := [mov .x0 .x19, mov .x1 .x20, inputPointer .x2 arm64InverseFactor 96]
def finishCode : List Instr := restoreCode 96

def instructions := enterCode ++ [branch] ++ firstShift ++ [call arm64ShiftDelta 56] ++ secondFft ++
  [call arm64FftDelta 76,skip,call arm64FftDelta 84] ++ secondShift ++ [call arm64ShiftDelta 100] ++ finishCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

theorem fragments :
    checkStraightLine image 0 enterCode = true ∧
      decodeAt image 48 = some branch ∧
      checkStraightLine image 52 firstShift = true ∧
      decodeAt image 56 = some (call arm64ShiftDelta 56) ∧
      checkStraightLine image 60 secondFft = true ∧
      decodeAt image 76 = some (call arm64FftDelta 76) ∧
      decodeAt image 80 = some skip ∧
      decodeAt image 84 = some (call arm64FftDelta 84) ∧
      checkStraightLine image 88 secondShift = true ∧
      decodeAt image 100 = some (call arm64ShiftDelta 100) ∧
      checkStraightLine image 104 finishCode = true := by
  decide +kernel

inductive Code where
  | wrapper
  | transform (part : Fft.ARM64.Part)
  | shift (child : ShiftVals.ARM64.Image)

def imageAt (base : Word) : Code → Arm64.Program
  | .transform part => Fft.ARM64.imageAt (fftBase base) part
  | .wrapper => image base
  | .shift child => ShiftVals.ARM64.imageAt (shiftBase base) child

end Crypto.Kzg.CosetFft.ARM64
