import Models.BlsG2DecodeImage
import Proofs.BlsFp12Conjugate.ARMCode
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.Poly1305.ARM64Linked
import Proofs.X25519Mul.ARM64Program
import Proofs.BlsFp2Sqrt.ARMBranch

set_option maxRecDepth 12500
set_option maxHeartbeats 3000000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm routineImage decodeAt checkStraightLine fragment_replay
  checkStraightLine_permitted callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.BlsG2Decode.Image

abbrev Address := BitVec 64

def parserBase (base : Address) : Address := base + BitVec.ofInt 64 arm64UncompressDelta

def subgroupBase (base : Address) : Address := base + BitVec.ofInt 64 arm64SubgroupDelta

def wrapper := routineImage arm64Instructions

def pointCopy : List Instr :=
  [addImm .x11 .sp 0, addImm .x12 .x20 0] ++
    (List.replicate 18 Crypto.BlsFp12Conjugate.ARM64.copyPair).flatten

def capture : List Instr :=
  callerEnter 304 ++ [mov .x19 .x0, mov .x20 .x1, addImm .x1 .sp 0]

def subgroupArgs : List Instr := [addImm .x0 .sp 0, addImm .x1 .sp 288]

def predicateLoad : List Instr := [.ldr .W64 .X64 false .x9 (.Offset .sp 288)]

def finish (value : BitVec 16) : List Instr :=
  .moveWide .W64 .MOVZ .x0 value 0 :: callerLeave 304

def parserCall : Instr := .bl (BitVec.ofInt 64 (arm64UncompressDelta - 44))

def subgroupCall : Instr := .bl (BitVec.ofInt 64 (arm64SubgroupDelta - 60))

def parserBranch : Instr := .cbz .W64 true .x0 212

def subgroupBranch : Instr := .cbz .W64 false .x9 192

theorem fragments :
    checkStraightLine wrapper 0 capture = true ∧
    decodeAt wrapper 44 = some parserCall ∧
    decodeAt wrapper 48 = some parserBranch ∧
    checkStraightLine wrapper 52 subgroupArgs = true ∧
    decodeAt wrapper 60 = some subgroupCall ∧
    checkStraightLine wrapper 64 predicateLoad = true ∧
    decodeAt wrapper 68 = some subgroupBranch ∧
    checkStraightLine wrapper 72 pointCopy = true ∧
    checkStraightLine wrapper 224 (finish 0) = true ∧
    checkStraightLine wrapper 260 (finish 10) = true := by
  decide +kernel

#print axioms fragments
end Crypto.BlsG2Decode.ARM64
