import Models.KzgExtendedCellsImage
import Proofs.KzgFft.ARMLinked
import Proofs.KzgFrToBytes.ARMPath
import Proofs.KzgRootsOfUnity.Qualified.ARMLinked
import Proofs.KzgBitReversal.ARM64Equal

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ExtendedCells.ARM64

open Arm64 (Instr Reg)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.Poly1305.ARM64 (routineImage decodeAt checkStraightLine)

abbrev Word := BitVec 64

def rootsBase (base : Word) := base + BitVec.ofInt 64 arm64RootsDelta
def reversalBase (base : Word) := base + BitVec.ofInt 64 arm64ReversalDelta

def rootsCall : Instr := .bl (BitVec.ofInt 64 (arm64RootsDelta - arm64RootsCall))
def reversalCall : Instr := .bl (BitVec.ofInt 64 (arm64ReversalDelta - arm64ReversalCall))

def inputAddress (base : Word) (delta : Int) : Word := base + BitVec.ofInt 64 delta

def inputPointer (r : Reg) (delta : Int) (site : Nat) : Instr :=
  .adr false r (BitVec.ofInt 64 (delta - site))

def enterCode : List Instr :=
  saveCode 96 ++ [mov .x19 .x1, mov .x20 .x2, mov .x21 .x3,
    .addSubImm .W64 .ADD .x9 .x1 32 true, movz .x10 16384]

def padCode : List Instr :=
  [.ldr .W64 .X64 false .x11 (.Offset .x0 0),
   .str .X64 .x11 (.Offset .x1 0), .str .X64 .xzr (.Offset .x9 0),
   .addSubImm .W64 .ADD .x0 .x0 8 false, .addSubImm .W64 .ADD .x1 .x1 8 false,
   .addSubImm .W64 .ADD .x9 .x9 8 false, .addSubImm .W64 .SUB .x10 .x10 1 false]

def padBranch : Instr := .cbz .W64 true .x10 (-28#64)

def prepareRoots : List Instr :=
  [mov .x0 .x20, mov .x1 .x0, inputPointer .x0 arm64RootsOrderDelta 88]

def prepareReversal : List Instr :=
  [mov .x0 .x19, inputPointer .x1 arm64ReversalOrderDelta 120,
   inputPointer .x2 arm64ReversalStrideDelta 124]

def fftBase (base : Word) := inputAddress base arm64FftDelta
def fftCall : Instr := .bl (BitVec.ofInt 64 (arm64FftDelta - arm64FftCall))

def prepareFft : List Instr :=
  [mov .x0 .x19, inputPointer .x1 arm64ReversalOrderDelta 100,
   mov .x2 .x20, inputPointer .x3 arm64InverseDelta 108]

def encodeBase (base : Word) := inputAddress base arm64EncodeDelta
def encodeCall : Instr := .bl (BitVec.ofInt 64 (arm64EncodeDelta - arm64EncodeCall))

def initEncode : List Instr := [movz .x22 8192]
def prepareEncode : List Instr := [mov .x0 .x19, mov .x1 .x21]
def nextEncode : List Instr :=
  [.addSubImm .W64 .ADD .x19 .x19 32 false, .addSubImm .W64 .ADD .x21 .x21 32 false,
   .addSubImm .W64 .SUB .x22 .x22 1 false]
def encodeBranch : Instr := .cbz .W64 true .x22 (-24#64)

def finishCode : List Instr := restoreCode 96

def instructions := enterCode ++ padCode ++ [padBranch] ++ prepareRoots ++
  [rootsCall] ++ prepareFft ++ [fftCall] ++ prepareReversal ++ [reversalCall] ++
  initEncode ++ prepareEncode ++ [encodeCall] ++ nextEncode ++ [encodeBranch] ++ finishCode

def image := routineImage arm64Instructions

theorem code_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some instructions := by
  decide +kernel

inductive Code where
  | encode (part : Crypto.Kzg.FrToBytes.ARM64.Image)
  | wrapper
  | transform (part : Crypto.Kzg.Fft.ARM64.Part)
  | roots (child : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Code)
  | reversal

def imageAt (base : Word) : Code → Arm64.Program
  | .transform part => Crypto.Kzg.Fft.ARM64.imageAt (fftBase base) part
  | .encode part => Crypto.Kzg.FrToBytes.ARM64.imageAt (encodeBase base) part
  | .wrapper => image base
  | .roots child => Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base) child
  | .reversal => Crypto.KzgBitReversal.ARM64.image (reversalBase base)

end Crypto.Kzg.ExtendedCells.ARM64
