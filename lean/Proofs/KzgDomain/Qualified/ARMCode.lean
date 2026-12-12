import Models.KzgDomainQualifiedImage
import Proofs.KzgRootsOfUnity.Qualified.ARMLinked
import Proofs.KzgBitReversal.ARM64Equal

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.ARM64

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
  saveCode 96 ++ [mov .x19 .x0, mov .x1 .x0, inputPointer .x0 arm64RootsOrderDelta 36]

def prepareReversal : List Instr :=
  [mov .x0 .x19, inputPointer .x1 arm64ReversalOrderDelta 48,
   inputPointer .x2 arm64ReversalStrideDelta 52]
def finishCode : List Instr := restoreCode 96

def instructions := prepareRoots ++ [rootsCall] ++ prepareReversal ++ [reversalCall] ++ finishCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

theorem fragments :
    checkStraightLine image 0 prepareRoots = true ∧
      decodeAt image arm64RootsCall = some rootsCall ∧
      checkStraightLine image 0x2c prepareReversal = true ∧
      decodeAt image arm64ReversalCall = some reversalCall ∧
      checkStraightLine image 0x3c finishCode = true := by
  decide +kernel

inductive Code where
  | domain
  | roots (child : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code)
  | reversal

def imageAt (base : Word) : Code → Arm64.Program
  | .domain => image base
  | .roots child => Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) child
  | .reversal => Crypto.KzgBitReversal.ARM64.image (reversalBase base)

end Crypto.Kzg.Domain.Qualified.ARM64
