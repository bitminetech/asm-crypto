import Models.KzgBlobToKzgCommitmentImage
import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Proofs.KzgFrInverse.RISCVReturn

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op move scalar nearCall)
open Crypto.Kzg.FrInverse.RISCV64 (frame epilogue)

def inputAddress (base : Addr) (delta : Int) := base + BitVec.ofInt 64 delta
def parseBase (base : Addr) := base + BitVec.ofInt 64 riscvParseDelta
def parseCall := nearCall riscvParseDelta riscvParseCall
def lincombBase (base : Addr) := base + BitVec.ofInt 64 riscvLincombDelta
def lincombCall := nearCall riscvLincombDelta riscvLincombCall
def compressBase (base : Addr) := base + BitVec.ofInt 64 riscvCompressDelta
def compressCall := nearCall riscvCompressDelta riscvCompressCall

def inputPointer (r : Reg) (delta : Int) (site : Nat) : List Op :=
  let disp := delta - site
  let hi := ((disp + 2048) / 4096) * 4096
  [scalar (.auipc r (BitVec.ofInt 64 hi)) 4, scalar (.addi r r (BitVec.ofInt 64 (disp - hi))) 4]

def enterCode := (frame 0).map Op.core ++ [move 9 10, move 18 11, move 19 12,move 20 13,
  .core (.core (.core (.core (.core (.lui 5 2097152))))),scalar (.load .double 6 19 0) 4]
def capacityBranch := scalar (.branch .ltu 6 5 120) 4
def prepareParse := [scalar (.addi 21 19 8) 4,move 12 21,move 10 18] ++ inputPointer 11 riscvCountDelta 56
def statusBranch := scalar (.branch .ne 10 0 66) 2
def allocate : List Op :=
  [.core (.core (.core (.core (.core (.lui 5 131072))))),scalar (.add 22 21 5) 4,
    move 10 22,move 11 9,move 12 21,scalar (.addi 13 0 4096) 2,scalar (.addi 14 22 144) 4]
def headers : List Op :=
  [scalar (.store .double 13 14 0) 2,scalar (.addi 5 0 36864) 2,scalar (.addi 5 5 296) 4,
    scalar (.slli 13 13 5) 2,scalar (.add 5 5 13) 2,scalar (.store .double 5 14 8) 4]
def arguments := [move 5 10,move 10 11,move 11 12,move 12 14,scalar (.addi 13 14 8) 4,move 14 5]
def prepareLincomb := allocate ++ headers ++ arguments
def prepareCompress := [move 10 22,move 11 20]
def success := [scalar (.addi 10 0 0) 2]
def finishCode := (epilogue 0).map Op.core
def shortCode := scalar (.addi 10 0 1) 2 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, statusBranch] ++ prepareLincomb ++ [lincombCall] ++ prepareCompress ++
  [compressCall] ++ success ++ finishCode ++ shortCode

def decoded := decodeSequence Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Op.width
  (byteLength riscvInstructions) 0 riscvInstructions

def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.BlobToKzgCommitment.RISCV64
