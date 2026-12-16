import Models.KzgEvalToCoeffImage
import Proofs.KzgFft.ARMLinked
import Proofs.KzgRootsOfUnity.Qualified.ARMLinked
import Proofs.KzgBitReversal.ARM64Equal

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def rootsBase (base : Word) := base + BitVec.ofInt 64 arm64RootsDelta
def reversalBase (base : Word) := base + BitVec.ofInt 64 arm64ReversalDelta

def rootsCall : Instr := .bl (BitVec.ofInt 64 (arm64RootsDelta - arm64RootsCall))
def reversalCall : Instr := .bl (BitVec.ofInt 64 (arm64ReversalDelta - arm64ReversalCall))

def inputAddress (base : Word) (delta : Int) : Word := base + BitVec.ofInt 64 delta

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def prepareRoots : List Instr :=
  saveCode 96 ++ [mov .x19 .x0, mov .x20 .x1, mov .x0 .x20, mov .x1 .x0, inputPointer .x0 arm64RootsOrderDelta 44]

def prepareReversal : List Instr :=
  [mov .x0 .x19, inputPointer .x1 arm64ReversalOrderDelta 56,
   inputPointer .x2 arm64ReversalStrideDelta 60]

def fftBase (base : Word) := inputAddress base arm64FftDelta
def fftCall : Instr := .bl (BitVec.ofInt 64 (arm64FftDelta - arm64FftCall))

def prepareFft : List Instr :=
  [mov .x0 .x19, inputPointer .x1 arm64ReversalOrderDelta 72,
   mov .x2 .x20, inputPointer .x3 arm64InverseDelta 80]

def finishCode : List Instr := restoreCode 96

def instructions := prepareRoots ++ [rootsCall] ++ prepareReversal ++ [reversalCall] ++ prepareFft ++ [fftCall] ++ finishCode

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
      checkStraightLine image 88 finishCode = true := by
  decide +kernel

inductive Code where
  | wrapper
  | transform (part : Crypto.Kzg.Fft.ARM64.Part)
  | roots (child : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code)
  | reversal

def imageAt (base : Word) : Code → Arm64.Program
  | .transform part => Crypto.Kzg.Fft.ARM64.imageAt (fftBase base) part
  | .wrapper => image base
  | .roots child => Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) child
  | .reversal => Crypto.KzgBitReversal.ARM64.image (reversalBase base)

end Crypto.Kzg.EvalToCoeff.ARM64
