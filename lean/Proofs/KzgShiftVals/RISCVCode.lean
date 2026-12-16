import Models.KzgShiftValsImage
import Proofs.KzgFrFromU64.RISCVCode

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Kzg.FrFromU64.RISCV64 (prologue epilogue)

def multiplyBase (base : Addr) := base + BitVec.ofInt 64 riscvMultiplyDelta

def nearCall (site : Nat) : Op :=
  .core (.core (.jal 1 (BitVec.ofInt 64 (riscvMultiplyDelta - site))))

def move (destination source : Reg) : Op := scalar (.add destination 0 source) 2

def shiftPrologue : List Op :=
  scalar (.addi 2 2 (-176#64)) 2 :: ((List.range 13).map fun i =>
    let register := if i = 0 then 1 else if i ≤ 2 then i + 7 else i + 15
    scalar (.store .double (BitVec.ofNat 5 register) 2 (BitVec.ofNat 64 (64 + 8 * i))) 2)

def shiftEpilogue : List Op :=
  (List.range 13).map (fun i =>
    let register := if i = 0 then 1 else if i ≤ 2 then i + 7 else i + 15
    scalar (.load .double (BitVec.ofNat 5 register) 2 (BitVec.ofNat 64 (64 + 8 * i))) 2) ++
  [scalar (.addi 2 2 176) 2, scalar .ret 2]

def enter : List Op := shiftPrologue ++ [move 9 10, scalar (.load .double 18 11 0) 4, move 19 12]

def locateOne : List Op :=
  [scalar (.auipc 29 16384) 4, scalar (.addi 29 29 (-1332#64)) 4,
   move 30 2, scalar (.addi 7 0 4) 2]

def copyWord : List Op :=
  [scalar (.load .double 28 29 0) 4, scalar (.store .double 28 30 0) 4,
   scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2,
   scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-14#64)) 4]

def startIndex : List Op := [scalar (.addi 20 0 0) 2]

def testIndex : List Op := [scalar (.branch .geu 20 18 90) 4]

def valueOperands : List Op :=
  [scalar (.slli 10 20 5) 4, scalar (.add 10 10 9) 2, move 11 2, scalar (.addi 12 2 32) 2]

def copyValue : List Op :=
  [scalar (.slli 5 20 5) 4, scalar (.add 5 5 9) 2, scalar (.addi 29 2 32) 4, move 30 5,
   scalar (.addi 7 0 4) 2]

def copyPower : List Op :=
  [scalar (.addi 29 2 32) 4, move 30 2, scalar (.addi 7 0 4) 2]

def powerOperands : List Op := [move 10 2, move 11 19, scalar (.addi 12 2 32) 2]

def nextIndex : List Op := [scalar (.addi 20 20 1) 2, scalar (.jump (-88#64)) 2]

def code : List Op :=
  enter ++ locateOne ++ copyWord ++ startIndex ++ testIndex ++ valueOperands ++ [nearCall riscvValueCall] ++
    copyValue ++ copyWord ++ powerOperands ++ [nearCall riscvPowerCall] ++
    copyPower ++ copyWord ++ nextIndex ++ [scalar (.addi 10 0 0) 2] ++ shiftEpilogue

def decoded := decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions

def instruction := instructionAt decoded

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by
  decide +kernel

end Crypto.Kzg.ShiftVals.RISCV64
