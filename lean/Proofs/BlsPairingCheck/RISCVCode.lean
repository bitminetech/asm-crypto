import Proofs.BlsPairingCheck.RISCVImage


set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.BlsPairingCheck.Image
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Reg)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def copyCycle : List Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
    scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
    scalar (.branch .ne 7 0 (-14#64)) 4]

def zeroCycle : List Op :=
  [scalar (.store .double 0 30 0) 4, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1#64)) 2,
    scalar (.branch .ne 7 0 (-8#64)) 4]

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

def capture := enter ++ [scalar (.add 9 0 10) 2,scalar (.add 18 0 11) 2,scalar (.add 19 0 12) 2,
  scalar (.load .double 20 9 0) 4,scalar (.addi 21 9 8) 4,scalar (.addi 22 0 0) 2]

def initAcc := locate 29 (riscvOneDelta-56-44) ++
  [scalar (.addi 29 29 56) 4,scalar (.add 30 0 18) 2,scalar (.addi 7 0 6) 2] ++
  copyCycle ++ [scalar (.addi 30 18 48) 4,scalar (.addi 7 0 66) 4] ++ zeroCycle

def testWord := [scalar (.load .double 6 29 0) 4,scalar (.or 5 5 6) 4,
  scalar (.addi 29 29 8) 2,scalar (.addi 7 7 (-1#64)) 2,scalar (.branch .ne 7 0 (-12#64)) 4]

def zero (r : Reg) (off n : BitVec 64) (len : Nat) :=
  [scalar (.addi 29 r off) 4,scalar (.addi 7 0 n) len,scalar (.addi 5 0 0) 2] ++ testWord

def g2Args := [scalar (.addi 5 0 576) 4,.core (.mul false 23 22 5),scalar (.add 23 23 18) 2,
  scalar (.addi 23 23 1152) 4,scalar (.addi 10 21 144) 4,scalar (.add 11 0 23) 2]
def g1Args := [scalar (.add 10 0 21) 2,scalar (.addi 11 23 192) 4]
def advance := [scalar (.addi 22 22 1) 2]
def bump := [scalar (.addi 21 21 432) 4,scalar (.addi 20 20 (-1#64)) 2]
def full := [scalar (.addi 5 0 4) 2,scalar (.branch .ne 22 5 (-104#64)) 4]
def conjArgs := [scalar (.addi 10 18 576) 4,scalar (.addi 11 18 1152) 4]
def millerArgs := conjArgs ++ [scalar (.add 12 0 22) 2,scalar (.addi 31 0 27) 2,
  scalar (.slli 31 31 7) 2,scalar (.add 13 18 31) 4]
def mulArgs := [scalar (.add 10 0 18) 2,scalar (.addi 11 18 1152) 4,scalar (.addi 12 18 576) 4]
def copyStart := [scalar (.addi 29 18 576) 4,scalar (.add 30 0 18) 2,scalar (.addi 7 0 72) 4]
def reset := [scalar (.addi 22 0 0) 2]
def finalArgs := [scalar (.addi 5 0 4096) 2,scalar (.addi 5 5 (-1208#64)) 4,
  scalar (.store .double 5 18 1152) 4] ++ mulArgs

def compareWord := [scalar (.load .double 6 29 0) 4,scalar (.load .double 28 30 0) 4,
  scalar (.xor 6 6 28) 4,scalar (.or 5 5 6) 4,scalar (.addi 29 29 8) 2,scalar (.addi 30 30 8) 2,
  scalar (.addi 7 7 (-1#64)) 2,scalar (.branch .ne 7 0 (-22#64)) 4]

def compareOne := locate 6 (riscvOneDelta-56-322) ++ [scalar (.addi 6 6 56) 4,
  scalar (.addi 29 18 576) 4,scalar (.add 30 0 6) 2,scalar (.addi 7 0 6) 2,
  scalar (.addi 5 0 0) 2] ++ compareWord

def publish : List Op := [.setIfZero 5 5,scalar (.store .double 5 19 0) 4]

def code := capture ++ initAcc ++ [scalar (.branch .ne 20 0 6) 4,scalar (.jump 196) 2] ++
  zero 21 96 6 2 ++ [scalar (.branch .eq 5 0 68) 4] ++
  zero 21 336 12 2 ++ [scalar (.branch .eq 5 0 40) 4] ++
  g2Args ++ [call riscvG2AffineDelta 180] ++ g1Args ++ [call riscvG1AffineDelta 190] ++
  advance ++ bump ++ [scalar (.branch .eq 20 0 10) 4] ++ full ++ [scalar (.branch .eq 22 0 86) 4] ++
  millerArgs ++ [call riscvMillerDelta 234] ++ conjArgs ++ [call riscvConjugateDelta 246] ++
  mulArgs ++ [call riscvMultiplyDelta 260] ++ copyStart ++ copyCycle ++ reset ++
  [scalar (.branch .ne 20 0 (-190#64)) 4] ++ finalArgs ++ [call riscvFinalDelta 318] ++
  compareOne ++ [scalar (.branch .ne 5 0 30) 4] ++ zero 18 624 66 4 ++ publish ++ release

def decoded := Crypto.Keccak256.decodeSequence decodeChunk Op.width
  (Crypto.Keccak256.byteLength riscvInstructions) 0 riscvInstructions

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

def fragment (offset : Nat) (ops : List Op) : Bool :=
  decoded.elim false fun all =>
    let suffix := all.dropWhile fun pair => pair.1 < offset
    (suffix.head?.map Prod.fst == some offset) && decide (((suffix.take ops.length).map Prod.snd) = ops)

theorem fragments :
    fragment 0 capture = true ∧
    fragment 44 initAcc = true ∧
    fragment 60 copyCycle = true ∧
    fragment 86 zeroCycle = true ∧
    fragment 104 (zero 21 96 6 2) = true ∧
    fragment 112 testWord = true ∧
    fragment 132 (zero 21 336 12 2) = true ∧
    fragment 160 g2Args = true ∧
    fragment 184 g1Args = true ∧
    fragment 194 advance = true ∧
    fragment 196 bump = true ∧
    fragment 206 full = true ∧
    fragment 216 millerArgs = true ∧
    fragment 238 conjArgs = true ∧
    fragment 250 mulArgs = true ∧
    fragment 264 copyStart = true ∧
    fragment 274 copyCycle = true ∧
    fragment 292 reset = true ∧
    fragment 298 finalArgs = true ∧
    fragment 322 compareOne = true ∧
    fragment 344 compareWord = true ∧
    fragment 374 (zero 18 624 66 4) = true ∧
    fragment 400 publish = true ∧
    fragment 408 release = true := by decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.BlsPairingCheck.RISCV64
