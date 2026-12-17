import Models.KzgComputeKzgProofImage
import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Proofs.KzgFrInverse.RISCVReturn

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op move scalar nearCall)
open Crypto.Kzg.FrInverse.RISCV64 (frame epilogue)

def inputAddress (base : Addr) (delta : Int) := base + BitVec.ofInt 64 delta
def parseBase (base : Addr) := base + BitVec.ofInt 64 riscvParseDelta
def parseCall := nearCall riscvParseDelta riscvParseCall
def decodeBase (base : Addr) := base + BitVec.ofInt 64 riscvDecodeDelta
def decodeCall := nearCall riscvDecodeDelta riscvDecodeCall
def openingBase (base : Addr) := base + BitVec.ofInt 64 riscvOpeningDelta
def openingCall := nearCall riscvOpeningDelta riscvOpeningCall
def encodeBase (base : Addr) := base + BitVec.ofInt 64 riscvEncodeDelta
def encodeCall := nearCall riscvEncodeDelta riscvEncodeCall
def compressBase (base : Addr) := base + BitVec.ofInt 64 riscvCompressDelta
def compressCall := nearCall riscvCompressDelta riscvCompressCall

def inputPointer (r : Reg) (delta : Int) (site : Nat) : List Op :=
  let disp := delta - site
  let hi := ((disp + 2048) / 4096) * 4096
  [scalar (.auipc r (BitVec.ofInt 64 hi)) 4, scalar (.addi r r (BitVec.ofInt 64 (disp - hi))) 4]

def enterCode := (frame 0).map Op.core ++ [move 9 10, move 18 11, move 19 12,move 20 13,move 21 14,move 22 15,
  .core (.core (.core (.core (.core (.lui 5 2097152))))),scalar (.load .double 6 20 0) 4]
def capacityBranch := scalar (.branch .ltu 6 5 118) 4
def prepareParse := [scalar (.addi 23 20 8) 4,move 12 23,move 10 18] ++ inputPointer 11 riscvCountDelta 60
def statusBranch := scalar (.branch .ne 10 0 64) 2
def prepareDecode : List Op :=
  [.core (.core (.core (.core (.core (.lui 5 131072))))),scalar (.add 24 23 5) 4,
    move 10 19,move 11 24]
def decodeBranch := scalar (.branch .ne 10 0 46) 2
def prepareOpening := [move 10 9,move 11 23,move 12 24,scalar (.addi 13 24 208) 4,
  scalar (.addi 14 24 64) 4,scalar (.addi 15 24 32) 4]
def prepareCompress := [scalar (.addi 10 24 64) 4,move 11 21]
def prepareEncode := [scalar (.addi 10 24 32) 4,move 11 22]
def success := [scalar (.addi 10 0 0) 2]
def finishCode := (epilogue 0).map Op.core
def shortCode := scalar (.addi 10 0 1) 2 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, statusBranch] ++ prepareDecode ++ [decodeCall, decodeBranch] ++
  prepareOpening ++ [openingCall] ++ prepareCompress ++
  [compressCall] ++ prepareEncode ++ [encodeCall] ++ success ++ finishCode ++ shortCode

def decoded := decodeSequence Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Op.width
  (byteLength riscvInstructions) 0 riscvInstructions

def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.ComputeKzgProof.RISCV64
