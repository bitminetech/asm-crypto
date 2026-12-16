import Models.KzgInterpolateImage
import Proofs.KzgFft.ARMLinked
import Proofs.KzgShiftVals.ARMEqual
import Proofs.KzgFrInverse.ARMQualified
import Proofs.KzgRootsOfUnity.Qualified.ARMLinked
import Proofs.KzgBitReversal.ARM64Equal

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def rootsBase (base : Word) := base + BitVec.ofInt 64 arm64RootsDelta
def reversalBase (base : Word) := BitVec.ofInt 64 arm64ReversalDelta + base

def rootsCall : Instr := .bl (BitVec.ofInt 64 (arm64RootsDelta - arm64RootsCall))
def reversalCall : Instr := .bl (BitVec.ofInt 64 (arm64ReversalDelta - arm64ReversalCall))

def inputAddress (base : Word) (delta : Int) : Word := BitVec.ofInt 64 delta + base

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def prepareRoots : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x21 .x1, mov .x20 .x2, mov .x1 .x20, inputPointer .x0 arm64RootsOrderDelta 44]

def prepareReversal : List Instr :=
  [mov .x0 .x19, inputPointer .x1 arm64ReversalOrderDelta 56,
   inputPointer .x2 arm64ReversalStrideDelta 60]

def fftBase (base : Word) := BitVec.ofInt 64 arm64FftDelta + base
def fftCall : Instr := .bl (BitVec.ofInt 64 (arm64FftDelta - arm64FftCall))

def prepareFft : List Instr :=
  [mov .x0 .x19, inputPointer .x1 arm64ReversalOrderDelta 72,
   mov .x2 .x20, inputPointer .x3 arm64InverseDelta 80]

def invertBase (base : Word) := inputAddress base arm64InvertDelta
def invertCall : Instr := .bl (BitVec.ofInt 64 (arm64InvertDelta - arm64InvertCall))
def prepareInvert : List Instr := [mov .x0 .x21,.addSubImm .W64 .ADD .x1 .x20 2048 false]
def shiftBase (base : Word) := inputAddress base arm64ShiftDelta
def shiftCall : Instr := .bl (BitVec.ofInt 64 (arm64ShiftDelta - arm64ShiftCall))
def prepareShift : List Instr :=
  [mov .x0 .x19,inputPointer .x1 arm64ReversalOrderDelta 104,.addSubImm .W64 .ADD .x2 .x20 2048 false]

def finishCode : List Instr := restoreCode 96

def instructions := prepareRoots ++ [rootsCall] ++ prepareReversal ++ [reversalCall] ++ prepareFft ++ [fftCall] ++
    prepareInvert ++ [invertCall] ++ prepareShift ++ [shiftCall] ++ finishCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

theorem fragments :
    checkStraightLine image 0 prepareRoots = true ∧
      decodeAt image arm64RootsCall = some rootsCall ∧
      checkStraightLine image 52 prepareReversal = true ∧
      decodeAt image arm64ReversalCall = some reversalCall ∧
      checkStraightLine image 68 prepareFft = true ∧
      decodeAt image arm64FftCall = some fftCall ∧
      checkStraightLine image 88 prepareInvert = true ∧
      decodeAt image arm64InvertCall = some invertCall ∧
      checkStraightLine image 100 prepareShift = true ∧
      decodeAt image arm64ShiftCall = some shiftCall ∧
      checkStraightLine image 116 finishCode = true := by
  decide +kernel

inductive Code where
  | invert (child : FrInverse.Qualified.ARM64.Image)
  | shift (child : ShiftVals.ARM64.Image)
  | wrapper
  | transform (part : Crypto.Kzg.Fft.ARM64.Part)
  | roots (child : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code)
  | reversal

def imageAt (base : Word) : Code → Arm64.Program
  | .transform part => Crypto.Kzg.Fft.ARM64.imageAt (fftBase base) part
  | .invert child => FrInverse.Qualified.ARM64.imageAt (invertBase base) child
  | .shift child => ShiftVals.ARM64.imageAt (shiftBase base) child
  | .wrapper => image base
  | .roots child => Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) child
  | .reversal => Crypto.KzgBitReversal.ARM64.image (reversalBase base)

end Crypto.Kzg.Interpolate.ARM64
