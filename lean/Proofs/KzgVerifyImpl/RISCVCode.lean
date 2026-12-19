import Proofs.KzgVerifyImpl.RISCVImage


set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

namespace Crypto.Kzg.VerifyImpl.RISCV64

open Crypto.KzgVerifyImpl.Image
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Reg)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def copyCycle : List Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
    scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
    scalar (.branch .ne 7 0 (-14#64)) 4]

def enter : List Op :=
  [scalar (.addi 2 2 (-112#64)) 2,
   scalar (.store .double 1 2 0) 2,
   scalar (.store .double 8 2 8) 2,
   scalar (.store .double 9 2 16) 2,
   scalar (.store .double 18 2 24) 2,
   scalar (.store .double 19 2 32) 2,
   scalar (.store .double 20 2 40) 2,
   scalar (.store .double 21 2 48) 2,
   scalar (.store .double 22 2 56) 2,
   scalar (.store .double 23 2 64) 2,
   scalar (.store .double 24 2 72) 2,
   scalar (.store .double 25 2 80) 2,
   scalar (.store .double 26 2 88) 2,
   scalar (.store .double 27 2 96) 2]

def release : List Op :=
  [scalar (.load .double 1 2 0) 2,
   scalar (.load .double 8 2 8) 2,
   scalar (.load .double 9 2 16) 2,
   scalar (.load .double 18 2 24) 2,
   scalar (.load .double 19 2 32) 2,
   scalar (.load .double 20 2 40) 2,
   scalar (.load .double 21 2 48) 2,
   scalar (.load .double 22 2 56) 2,
   scalar (.load .double 23 2 64) 2,
   scalar (.load .double 24 2 72) 2,
   scalar (.load .double 25 2 80) 2,
   scalar (.load .double 26 2 88) 2,
   scalar (.load .double 27 2 96) 2,
   scalar (.addi 2 2 112) 2,scalar .ret 2]

def locate (reg : Reg) (disp : Int) : List Op :=
  let high := (disp + 2048) / 4096 * 4096
  [scalar (.auipc reg (BitVec.ofInt 64 high)) 4,scalar (.addi reg reg (BitVec.ofInt 64 (disp-high))) 4]

def call (delta : Int) (site : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (delta-site)))))


def capture := [scalar (.add 9 0 10) 2,scalar (.add 18 0 11) 2,scalar (.add 19 0 12) 2,
  scalar (.addi 20 18 384) 4]
def negY := [scalar (.addi 10 18 320) 4,scalar (.addi 11 18 1256) 4]
def canonY := [scalar (.addi 10 18 1256) 4,scalar (.addi 11 18 352) 4]
def startGenerator := locate 5 (riscvGeneratorDelta-62) ++
  [scalar (.add 29 0 5) 2,scalar (.addi 30 20 8) 4,scalar (.addi 7 0 12) 2]
def startOne (site : Int) (off : BitVec 64) := locate 29 (riscvOneDelta-site-56) ++
  [scalar (.addi 29 29 56) 4,scalar (.addi 30 20 off) 4,scalar (.addi 7 0 6) 2]
def genP := startGenerator ++ copyCycle ++ startOne 96 104 ++ copyCycle
def mulP := [scalar (.addi 10 20 8) 4,scalar (.addi 11 18 352) 4,scalar (.addi 12 18 1256) 4]
def addP := [scalar (.add 10 0 18) 2,scalar (.addi 11 18 1256) 4,scalar (.addi 12 20 8) 4]
def startTwist (site : Int) (off : BitVec 64) := locate 5 (riscvTwistDelta-site) ++
  [scalar (.add 29 0 5) 2,scalar (.addi 30 20 off) 4,scalar (.addi 7 0 24) 2]
def startZero (off : BitVec 64) := [scalar (.addi 30 20 off) 4,scalar (.addi 7 0 6) 2]
def zeroCycle := [scalar (.store .double 0 30 0) 4,scalar (.addi 30 30 8) 2,
  scalar (.addi 7 7 (-1#64)) 2,scalar (.branch .ne 7 0 (-8#64)) 4]
def genH := startTwist 162 152 ++ copyCycle ++ startOne 196 344 ++ copyCycle ++ startZero 392 ++ zeroCycle
def negH := [scalar (.addi 10 5 96) 4,scalar (.addi 11 20 248) 4]
def startKey := [scalar (.addi 29 18 144) 4,scalar (.addi 30 20 440) 4,scalar (.addi 7 0 18) 2]
def copyKey := copyCycle
def negZ := [scalar (.addi 10 18 288) 4,scalar (.addi 11 18 1256) 4]
def canonZ := canonY
def genQ := startTwist 314 584 ++ copyCycle ++ startOne 348 776 ++ copyCycle ++ startZero 824 ++ zeroCycle
def mulQ := [scalar (.addi 10 20 584) 4,scalar (.addi 11 18 352) 4,scalar (.addi 12 18 1256) 4]
def addQ := [scalar (.add 10 0 9) 2,scalar (.addi 11 18 1256) 4,scalar (.addi 12 20 584) 4]
def count := [scalar (.addi 5 0 2) 2,scalar (.store .double 5 20 0) 4]
def pairing := [scalar (.add 10 0 20) 2,scalar (.addi 11 18 1256) 4,scalar (.add 12 0 19) 2]

def code :=
  enter ++
  capture ++
  negY ++ [call riscvNegDelta 46] ++
  canonY ++ [call riscvCanonicalDelta 58] ++
  genP ++
  mulP ++ [call riscvG1MulDelta 144] ++
  addP ++ [call riscvG1AddDelta 158] ++
  genH ++
  negH ++ [call riscvFp2NegDelta 258] ++
  startKey ++
  copyKey ++
  negZ ++ [call riscvNegDelta 298] ++
  canonZ ++ [call riscvCanonicalDelta 310] ++
  genQ ++
  mulQ ++ [call riscvG2MulDelta 414] ++
  addQ ++ [call riscvG2AddDelta 428] ++
  count ++
  pairing ++ [call riscvPairingDelta 446] ++
  release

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
    fragment 38 negY = true ∧
    fragment 50 canonY = true ∧
    fragment 62 genP = true ∧
    fragment 132 mulP = true ∧
    fragment 148 addP = true ∧
    fragment 162 genH = true ∧
    fragment 250 negH = true ∧
    fragment 262 startKey = true ∧
    fragment 272 copyKey = true ∧
    fragment 290 negZ = true ∧
    fragment 302 canonZ = true ∧
    fragment 314 genQ = true ∧
    fragment 402 mulQ = true ∧
    fragment 418 addQ = true ∧
    fragment 432 count = true ∧
    fragment 438 pairing = true ∧
    fragment 450 release = true := by decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.Kzg.VerifyImpl.RISCV64
