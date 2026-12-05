import Models.KzgDomainImage
import Proofs.KzgRootsOfUnity.ARMEqual
import Proofs.KzgBitReversal.ARM64Equal

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (Instr)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def rootsBase (base : Word) := base + BitVec.ofInt 64 arm64RootsDelta
def reversalBase (base : Word) := base + BitVec.ofInt 64 arm64ReversalDelta

def rootsCall : Instr := .bl (BitVec.ofInt 64 (arm64RootsDelta - arm64RootsCall))
def reversalCall : Instr := .bl (BitVec.ofInt 64 (arm64ReversalDelta - arm64ReversalCall))

def prepareRoots : List Instr := saveCode 96 ++ [mov .x19 .x0, movz .x1 4096]
def prepareReversal : List Instr := [mov .x0 .x19, movz .x1 4096, movz .x2 32]
def finishCode : List Instr := restoreCode 96

def instructions := prepareRoots ++ [rootsCall] ++ prepareReversal ++ [reversalCall] ++ finishCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

theorem fragments :
    checkStraightLine image 0 prepareRoots = true ∧
      decodeAt image arm64RootsCall = some rootsCall ∧
      checkStraightLine image 0x28 prepareReversal = true ∧
      decodeAt image arm64ReversalCall = some reversalCall ∧
      checkStraightLine image 0x38 finishCode = true := by
  decide +kernel

inductive Code where
  | domain
  | roots (child : Crypto.Kzg.RootsOfUnity.ARM64.Code)
  | reversal

def imageAt (base : Word) : Code → Arm64.Program
  | .domain => image base
  | .roots child => Crypto.Kzg.RootsOfUnity.ARM64.imageAt (rootsBase base) child
  | .reversal => Crypto.KzgBitReversal.ARM64.image (reversalBase base)

end Crypto.Kzg.Domain.ARM64
