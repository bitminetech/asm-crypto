import Models.KzgComputeChallengeImage
import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Proofs.KzgFrInverse.RISCVReturn

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op move scalar nearCall)
open Crypto.Kzg.FrInverse.RISCV64 (frame epilogue)

def inputAddress (base : Addr) (delta : Int) := base + BitVec.ofInt 64 delta
def parseBase (base : Addr) := base + BitVec.ofInt 64 riscvParseDelta
def parseCall := nearCall riscvParseDelta riscvParseCall
def validateBase (base : Addr) := base + BitVec.ofInt 64 riscvValidateDelta
def validateCall := nearCall riscvValidateDelta riscvValidateCall
def hashBase (base : Addr) := base + BitVec.ofInt 64 riscvHashDelta
def hashCall := nearCall riscvHashDelta riscvHashCall
def encodeBase (base : Addr) := base + BitVec.ofInt 64 riscvEncodeDelta
def encodeCall := nearCall riscvEncodeDelta riscvEncodeCall

def inputPointer (r : Reg) (delta : Int) (site : Nat) : List Op :=
  let disp := delta - site
  let hi := ((disp + 2048) / 4096) * 4096
  [scalar (.auipc r (BitVec.ofInt 64 hi)) 4, scalar (.addi r r (BitVec.ofInt 64 (disp - hi))) 4]

def enterCode := (frame 0).map Op.core ++ [move 9 10, move 18 11, move 19 12, move 20 13,
  .core (.core (.core (.core (.core (.lui 5 2097152))))),scalar (.load .double 6 19 0) 4]
def capacityBranch := scalar (.branch .ltu 6 5 136) 4
def prepareParse := [scalar (.addi 21 19 8) 4,move 12 21,move 10 9] ++ inputPointer 11 riscvCountDelta 56
def statusBranch := scalar (.branch .ne 10 0 82) 2
def high (r : Reg) : Op := .core (.core (.core (.core (.core (.lui r 131072)))))
def prepareValidate := [move 10 18,high 5,scalar (.add 11 21 5) 4]
def pointBranch := scalar (.branch .ne 10 0 128) 2
def prepareHash := [high 5,scalar (.addi 5 5 144) 4,scalar (.add 13 21 5) 4,move 10 9,move 11 18,
  high 5,scalar (.addi 5 5 176) 4,scalar (.add 12 21 5) 4,high 5,scalar (.addi 5 5 168) 4,
  scalar (.store .double 5 12 0) 4]
def prepareEncode := [high 31,scalar (.addi 31 31 144) 4,scalar (.add 10 21 31) 4,move 11 20]
def success := [scalar (.addi 10 0 0) 2]
def finishCode := (epilogue 0).map Op.core
def shortCode := scalar (.addi 10 0 1) 2 :: finishCode

def invalidCode := scalar (.addi 10 0 13) 2 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, statusBranch] ++ prepareValidate ++ [validateCall, pointBranch] ++
  prepareHash ++ [hashCall] ++ prepareEncode ++ [encodeCall] ++ success ++ finishCode ++ shortCode ++ invalidCode

def decoded := decodeSequence Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Op.width
  (byteLength riscvInstructions) 0 riscvInstructions

def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.ComputeChallenge.RISCV64
