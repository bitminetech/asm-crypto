import Proofs.BlsMillerLoop.RISCVImage
import Proofs.BlsFp12CyclotomicPow.RISCVFragments

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.BlsMillerLoop.Image
open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op scalar copyCycle zeroCycle)
open Crypto.RISCV64 (Reg)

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

def beginPass : List Op := [scalar (.add 23 0 18) 2,scalar (.add 24 0 19) 2]

def capture : List Op := enter ++ [scalar (.add 9 0 10) 2,scalar (.add 18 0 11) 2,
  scalar (.add 19 0 12) 2,scalar (.add 20 0 13) 2] ++ beginPass

def locate (reg : Reg) (disp : Int) : List Op :=
  let high := (disp + 2048) / 4096 * 4096
  [scalar (.auipc reg (BitVec.ofInt 64 high)) 4,scalar (.addi reg reg (BitVec.ofInt 64 (disp-high))) 4]

def one (site : Int) := locate 29 (riscvOneDelta-56-site) ++ [scalar (.addi 29 29 56) 4]

def bump : List Op := [scalar (.addi 23 23 576) 4,scalar (.addi 24 24 (-1#64)) 2]

def seed : List Op := [scalar (.add 29 0 23) 2,scalar (.addi 30 23 288) 4,scalar (.addi 7 0 24) 2] ++
  copyCycle ++ one 66 ++ [scalar (.addi 30 23 480) 4,scalar (.addi 7 0 6) 2] ++ copyCycle ++
  [scalar (.addi 30 23 528) 4,scalar (.addi 7 0 6) 2] ++ zeroCycle ++ bump ++
  [scalar (.branch .ne 24 0 (-86#64)) 4]

def initAcc : List Op := one 130 ++ [scalar (.add 30 0 9) 2,scalar (.addi 7 0 6) 2] ++ copyCycle ++
  [scalar (.addi 30 9 48) 4,scalar (.addi 7 0 66) 4] ++ zeroCycle ++ locate 5 (riscvXDelta-184) ++
  [scalar (.load .double 21 5 0) 4,scalar (.addi 22 0 62) 4]

def squareArgs : List Op := [scalar (.add 10 0 9) 2,scalar (.add 11 0 20) 2]
def mulArgs : List Op := squareArgs ++ [scalar (.addi 12 20 288) 4]

def copyBack (sq : Bool) : List Op :=
  [if sq then scalar (.add 29 0 20) 2 else scalar (.addi 29 20 288) 4,
   scalar (.add 30 0 9) 2,scalar (.addi 7 0 72) 4] ++ copyCycle

def squareBlock : List Op :=
  [scalar (.addi 5 0 62) 4,scalar (.branch .eq 22 5 38) 4] ++ squareArgs ++
  [call riscvSquareDelta 212] ++ copyBack true

def stepArgs (add : Bool) : List Op :=
  if add then [scalar (.add 11 0 23) 2,scalar (.addi 12 23 192) 4,scalar (.add 13 0 20) 2]
  else [scalar (.addi 11 23 192) 4,scalar (.add 12 0 20) 2]

def steps : List Op :=
  [scalar (.addi 10 23 288) 4,scalar (.branch .ne 25 0 16) 4] ++
  stepArgs false ++ [call riscvDoubleDelta 262,scalar (.jump 14) 2] ++
  stepArgs true ++ [call riscvAddDelta 276] ++ mulArgs ++ [call riscvMulLineDelta 288] ++
  copyBack false ++ bump ++ [scalar (.branch .ne 24 0 (-78#64)) 4]

def testBit : List Op := [scalar (.branch .ne 25 0 16) 4,.shiftRight 25 21 22,
  scalar (.andi 25 25 1) 4,scalar (.branch .ne 25 0 (-98#64)) 4]

def latch : List Op := [scalar (.addi 22 22 (-1#64)) 2,.branchNegative 22 6,scalar (.jump (-152#64)) 2]

def code := capture ++ seed ++ initAcc ++ squareBlock ++ [scalar (.addi 25 0 0) 2] ++ beginPass ++
  steps ++ testBit ++ latch ++ release

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

def fragment (offset : Nat) (ops : List Op) : Bool :=
  decoded.elim false fun all =>
    let suffix := all.dropWhile fun pair => pair.1 < offset
    (suffix.head?.map Prod.fst == some offset) && decide (((suffix.take ops.length).map Prod.snd) = ops)

theorem fragments :
    fragment 0 capture = true ∧ fragment 40 seed = true ∧ fragment 130 initAcc = true ∧
    fragment 200 squareBlock = true ∧ fragment 244 beginPass = true ∧ fragment 248 steps = true ∧
    fragment 330 testBit = true ∧ fragment 346 latch = true ∧ fragment 354 release = true := by
  decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.BlsMillerLoop.RISCV64
