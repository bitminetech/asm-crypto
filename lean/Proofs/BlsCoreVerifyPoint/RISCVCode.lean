import Proofs.BlsCoreVerifyPoint.RISCVImage


set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

namespace Crypto.BlsCoreVerifyPoint.RISCV64

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Reg)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def copyCycle : List Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
    scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
    scalar (.branch .ne 7 0 (-14#64)) 4]

def enter : List Op :=
  [scalar (.addi 2 2 (-128#64)) 2,
   scalar (.store .double 1 2 16) 2,
   scalar (.store .double 8 2 24) 2,
   scalar (.store .double 9 2 32) 2,
   scalar (.store .double 18 2 40) 2,
   scalar (.store .double 19 2 48) 2,
   scalar (.store .double 20 2 56) 2,
   scalar (.store .double 21 2 64) 2,
   scalar (.store .double 22 2 72) 2,
   scalar (.store .double 23 2 80) 2,
   scalar (.store .double 24 2 88) 2,
   scalar (.store .double 25 2 96) 2,
   scalar (.store .double 26 2 104) 2,
   scalar (.store .double 27 2 112) 2]

def release : List Op :=
  [scalar (.load .double 1 2 16) 2,
   scalar (.load .double 8 2 24) 2,
   scalar (.load .double 9 2 32) 2,
   scalar (.load .double 18 2 40) 2,
   scalar (.load .double 19 2 48) 2,
   scalar (.load .double 20 2 56) 2,
   scalar (.load .double 21 2 64) 2,
   scalar (.load .double 22 2 72) 2,
   scalar (.load .double 23 2 80) 2,
   scalar (.load .double 24 2 88) 2,
   scalar (.load .double 25 2 96) 2,
   scalar (.load .double 26 2 104) 2,
   scalar (.load .double 27 2 112) 2,
   scalar (.addi 2 2 128) 2,scalar .ret 2]

def locate (reg : Reg) (disp : Int) : List Op :=
  let high := (disp + 2048) / 4096 * 4096
  [scalar (.auipc reg (BitVec.ofInt 64 high)) 4,scalar (.addi reg reg (BitVec.ofInt 64 (disp-high))) 4]

def call (delta : Int) (site : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (delta-site)))))

def capture := [scalar (.add 9 0 10) 2,scalar (.add 18 0 11) 2,scalar (.add 19 0 12) 2,
  scalar (.add 20 0 13) 2,scalar (.add 21 0 14) 2]
def clear := [scalar (.store .double 0 21 0) 4]
def parseArgs := [scalar (.add 10 0 19) 2,scalar (.addi 11 20 152) 4]
def groupArgs := [scalar (.addi 10 20 152) 4,scalar (.add 11 0 2) 2]
def readTest := [scalar (.load .double 5 2 0) 2]
def startKey := [scalar (.add 29 0 9) 2,scalar (.addi 30 20 584) 4,scalar (.addi 7 0 18) 2]
def negArgs := [scalar (.addi 10 20 584) 4,scalar (.addi 11 20 440) 4]
def hashArgs := [scalar (.add 10 0 18) 2] ++ locate 11 (riscvDstDelta-110) ++
  [scalar (.addi 12 20 880) 4,scalar (.addi 13 20 584) 4]
def startGenerator := locate 5 (riscvGeneratorDelta-132) ++
  [scalar (.add 29 0 5) 2,scalar (.addi 30 20 8) 4,scalar (.addi 7 0 12) 2]
def startOne := locate 29 (riscvOneDelta-166-56) ++
  [scalar (.addi 29 29 56) 4,scalar (.addi 30 20 104) 4,scalar (.addi 7 0 6) 2]
def pairArgs := [scalar (.addi 5 0 2) 2,scalar (.store .double 5 20 0) 4,
  scalar (.add 10 0 20) 2,scalar (.addi 11 20 880) 4,scalar (.add 12 0 21) 2]

def code := enter ++ capture ++ clear ++ parseArgs ++
  [call riscvUncompressDelta 48,scalar (.branch .ne 10 0 168) 2] ++
  groupArgs ++ [call riscvSubgroupDelta 60] ++ readTest ++ [scalar (.branch .eq 5 0 154) 4] ++
  startKey ++ copyCycle ++ negArgs ++ [call riscvNegDelta 104] ++ hashArgs ++
  [call riscvHashDelta 126,scalar (.branch .ne 10 0 90) 2] ++ startGenerator ++ copyCycle ++
  startOne ++ copyCycle ++ pairArgs ++ [call riscvPairingDelta 216] ++ release

def decoded := Crypto.Keccak256.decodeSequence decodeChunk Op.width
  (Crypto.Keccak256.byteLength riscvInstructions) 0 riscvInstructions

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

def fragment (offset : Nat) (ops : List Op) : Bool :=
  decoded.elim false fun all =>
    let suffix := all.dropWhile fun pair => pair.1 < offset
    (suffix.head?.map Prod.fst == some offset) && decide (((suffix.take ops.length).map Prod.snd) = ops)

theorem fragments :
    fragment 0 enter = true ∧
    fragment 28 capture = true ∧
    fragment 38 clear = true ∧
    fragment 42 parseArgs = true ∧
    fragment 54 groupArgs = true ∧
    fragment 64 readTest = true ∧
    fragment 70 startKey = true ∧
    fragment 78 copyCycle = true ∧
    fragment 96 negArgs = true ∧
    fragment 108 hashArgs = true ∧
    fragment 132 startGenerator = true ∧
    fragment 148 copyCycle = true ∧
    fragment 166 startOne = true ∧
    fragment 184 copyCycle = true ∧
    fragment 202 pairArgs = true ∧
    fragment 220 release = true := by decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.BlsCoreVerifyPoint.RISCV64
