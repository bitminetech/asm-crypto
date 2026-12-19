import Proofs.BlsFastVerify.RISCVImage


set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

namespace Crypto.BlsFastVerify.RISCV64

open Crypto.BlsFastVerify.Image
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Reg)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def enter : List Op :=
  [scalar (.addi 2 2 (-304#64)) 2,
   scalar (.store .double 1 2 192) 2,
   scalar (.store .double 8 2 200) 2,
   scalar (.store .double 9 2 208) 2,
   scalar (.store .double 18 2 216) 2,
   scalar (.store .double 19 2 224) 2,
   scalar (.store .double 20 2 232) 2,
   scalar (.store .double 21 2 240) 2,
   scalar (.store .double 22 2 248) 2,
   scalar (.store .double 23 2 256) 2,
   scalar (.store .double 24 2 264) 2,
   scalar (.store .double 25 2 272) 2,
   scalar (.store .double 26 2 280) 2,
   scalar (.store .double 27 2 288) 2]

def release : List Op :=
  [scalar (.load .double 1 2 192) 2,
   scalar (.load .double 8 2 200) 2,
   scalar (.load .double 9 2 208) 2,
   scalar (.load .double 18 2 216) 2,
   scalar (.load .double 19 2 224) 2,
   scalar (.load .double 20 2 232) 2,
   scalar (.load .double 21 2 240) 2,
   scalar (.load .double 22 2 248) 2,
   scalar (.load .double 23 2 256) 2,
   scalar (.load .double 24 2 264) 2,
   scalar (.load .double 25 2 272) 2,
   scalar (.load .double 26 2 280) 2,
   scalar (.load .double 27 2 288) 2,
   scalar (.addi 2 2 304) 2,scalar .ret 2]

def call (delta : Int) (site : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (delta-site)))))

def capture := [scalar (.add 9 0 10) 2,scalar (.add 18 0 11) 2,scalar (.add 19 0 12) 2,
  scalar (.add 20 0 13) 2,scalar (.add 21 0 14) 2]
def clear := [scalar (.store .double 0 21 0) 4]

def aggregateArgs := [scalar (.addi 22 2 192) 4,scalar (.add 10 0 9) 2,scalar (.addi 11 22 (-192#64)) 4]
def gate := [scalar (.branch .ne 10 0 30) 2]
def compressArgs := [scalar (.addi 10 22 (-192#64)) 4,scalar (.addi 11 22 (-48#64)) 4]
def coreArgs := [scalar (.addi 10 22 (-48#64)) 4,scalar (.add 11 0 18) 2,
  scalar (.add 12 0 19) 2,scalar (.add 13 0 20) 2,scalar (.add 14 0 21) 2]

def code := enter ++ capture ++ clear ++ aggregateArgs ++ [call riscvAggregateDelta 52] ++ gate ++
  compressArgs ++ [call riscvCompressDelta 66] ++ coreArgs ++ [call riscvCoreDelta 82] ++ release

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
    fragment 42 aggregateArgs = true ∧
    fragment 56 gate = true ∧
    fragment 58 compressArgs = true ∧
    fragment 70 coreArgs = true ∧
    fragment 86 release = true := by
  decide +kernel

#print axioms exact_code
#print axioms fragments

end Crypto.BlsFastVerify.RISCV64
