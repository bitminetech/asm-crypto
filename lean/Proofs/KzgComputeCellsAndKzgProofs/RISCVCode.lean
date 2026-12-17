import Models.KzgComputeCellsAndKzgProofsImage
import Proofs.KzgRootsOfUnity.Qualified.RISCVCode
import Proofs.KzgFrInverse.RISCVReturn

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op move scalar nearCall)
open Crypto.Kzg.FrInverse.RISCV64 (frame epilogue)

def inputAddress (base : Addr) (delta : Int) := base + BitVec.ofInt 64 delta
def parseBase (base : Addr) := base + BitVec.ofInt 64 riscvParseDelta
def parseCall := nearCall riscvParseDelta riscvParseCall
def coeffBase (base : Addr) := base + BitVec.ofInt 64 riscvCoeffDelta
def coeffCall := nearCall riscvCoeffDelta riscvCoeffCall
def fk20Base (base : Addr) := base + BitVec.ofInt 64 riscvFk20Delta
def fk20Call := nearCall riscvFk20Delta riscvFk20Call

def inputPointer (r : Reg) (delta : Int) (site : Nat) : List Op :=
  let disp := delta - site
  let hi := ((disp + 2048) / 4096) * 4096
  [scalar (.auipc r (BitVec.ofInt 64 hi)) 4, scalar (.addi r r (BitVec.ofInt 64 (disp - hi))) 4]

def enterCode := (frame 0).map Op.core ++ [move 9 10, move 18 11, move 19 12,move 20 13,move 21 14,
  .core (.core (.core (.core (.core (.lui 5 2097152))))),scalar (.load .double 6 19 0) 4]
def capacityBranch := scalar (.branch .ltu 6 5 92) 4
def prepareParse := [scalar (.addi 22 19 8) 4,move 12 22,move 10 18] ++ inputPointer 11 riscvCountDelta 58
def statusBranch := scalar (.branch .ne 10 0 38) 2
def prepareCoeff : List Op :=
  [move 10 22,.core (.core (.core (.core (.core (.lui 5 131072))))),scalar (.add 11 22 5) 4]
def prepareFk20 : List Op := [move 10 9,move 11 22,
  .core (.core (.core (.core (.core (.lui 5 262144))))),scalar (.add 12 22 5) 4,move 13 20,move 14 21]
def success := [scalar (.addi 10 0 0) 2]
def finishCode := (epilogue 0).map Op.core
def shortCode := scalar (.addi 10 0 1) 2 :: finishCode

def instructions := enterCode ++ [capacityBranch] ++ prepareParse ++
  [parseCall, statusBranch] ++ prepareCoeff ++ [coeffCall] ++ prepareFk20 ++
  [fk20Call] ++ success ++ finishCode ++ shortCode

def decoded := decodeSequence Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.decodeChunk Op.width
  (byteLength riscvInstructions) 0 riscvInstructions

def instruction := instructionAt decoded

set_option maxRecDepth 8192 in
theorem code_exact : decoded.map (List.map Prod.snd) = some instructions := by
  decide +kernel

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
