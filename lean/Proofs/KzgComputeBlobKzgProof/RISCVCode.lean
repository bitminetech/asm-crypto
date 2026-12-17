import Models.KzgComputeBlobKzgProofImage
import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Proofs.KzgFrInverse.RISCVReturn

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op move scalar nearCall)
open Crypto.Kzg.FrInverse.RISCV64 (frame epilogue)

def inputAddress (base : Addr) (delta : Int) := base + BitVec.ofInt 64 delta
def parseBase (base : Addr) := base + BitVec.ofInt 64 riscvParseDelta
def parseCall := nearCall riscvParseDelta riscvParseCall
def validateBase (base : Addr) := base + BitVec.ofInt 64 riscvValidateDelta
def validateCall := nearCall riscvValidateDelta riscvValidateCall
def openingBase (base : Addr) := base + BitVec.ofInt 64 riscvOpeningDelta
def openingCall := nearCall riscvOpeningDelta riscvOpeningCall
def hashBase (base : Addr) := base + BitVec.ofInt 64 riscvHashDelta
def hashCall := nearCall riscvHashDelta riscvHashCall
def compressBase (base : Addr) := base + BitVec.ofInt 64 riscvCompressDelta
def compressCall := nearCall riscvCompressDelta riscvCompressCall

def inputPointer (r : Reg) (delta : Int) (site : Nat) : List Op :=
  let disp := delta - site
  let hi := ((disp + 2048) / 4096) * 4096
  [scalar (.auipc r (BitVec.ofInt 64 hi)) 4, scalar (.addi r r (BitVec.ofInt 64 (disp - hi))) 4]

def enterCode := (frame 0).map Op.core ++ [move 9 10, move 18 11, move 19 12,move 20 13,move 21 14,
  .core (.core (.core (.core (.core (.lui 5 2097152))))),scalar (.load .double 6 20 0) 4]
def capacityBranch := scalar (.branch .ltu 6 5 136) 4
def high : Op := .core (.core (.core (.core (.core (.lui 5 131072)))))
def prepareValidate := [scalar (.addi 22 20 8) 4,high,scalar (.add 23 22 5) 4,
  move 10 19,scalar (.addi 11 23 64) 4]
def invalidBranch := scalar (.branch .ne 10 0 142) 2
def prepareParse := [move 12 22,move 10 18] ++ inputPointer 11 riscvCountDelta 78
def statusBranch := scalar (.branch .ne 10 0 62) 2
def prepareHash := [move 13 23,move 10 18,move 11 19,scalar (.addi 12 23 208) 4,
  high,scalar (.addi 5 5 168) 4,scalar (.store .double 5 12 0) 4]
def prepareOpening := [move 10 9,move 11 22,move 12 23,scalar (.addi 13 23 208) 4,
  scalar (.addi 14 23 64) 4,scalar (.addi 15 23 32) 4]
def prepareCompress := [scalar (.addi 10 23 64) 4,move 11 21]
def success := [scalar (.addi 10 0 0) 2]
def finishCode := (epilogue 0).map Op.core
def shortCode := scalar (.addi 10 0 1) 2 :: finishCode

def invalidCode := scalar (.addi 10 0 13) 2 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareValidate ++
  [validateCall, invalidBranch] ++ prepareParse ++ [parseCall, statusBranch] ++
  prepareHash ++ [hashCall] ++ prepareOpening ++ [openingCall] ++ prepareCompress ++
  [compressCall] ++ success ++ finishCode ++ shortCode ++ invalidCode

def decoded := decodeSequence Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Op.width
  (byteLength riscvInstructions) 0 riscvInstructions

def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
