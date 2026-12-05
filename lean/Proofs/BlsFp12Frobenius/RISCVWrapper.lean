import Proofs.BlsFp12Frobenius.RISCVCode
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)

def scalarOp (instr : Crypto.RISCV64.Op) (width : Nat) : Op := .ordinary (.core (scalar instr width))

def capture : List Op := ((callerEnter 96).map (fun op => .ordinary (.core op))) ++
  [scalarOp (.add 9 0 10) 2, scalarOp (.add 18 0 11) 2, scalarOp (.auipc 19 0x6000) 4,
   scalarOp (.addi 19 19 144) 4, scalarOp (.addi 20 0 0) 2]

def addresses : List Op :=
  [scalarOp (.auipc 5 0x6000) 4, scalarOp (.addi 5 5 950) 4,
   scalarOp (.slli 6 20 2) 4, scalarOp (.add 5 5 6) 2, .unsignedHalfword 21 5 0, .unsignedHalfword 22 5 2,
   scalarOp (.add 6 18 21) 4]

def copySetup : List Op :=
  [scalarOp (.add 29 0 6) 2, scalarOp (.add 30 0 2) 2, scalarOp (.addi 7 0 6) 2]

def copy : List Op := Crypto.BlsFp12Conjugate.RISCV64.copyLoop.map .ordinary

def readyNegate : List Op := [scalarOp (.addi 10 2 48) 2, scalarOp (.addi 11 6 48) 4]

def callNegate : Op :=
  .ordinary (.core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvNegateDelta - riscvNegateOffset))))))

def readyMultiply : List Op :=
  [scalarOp (.addi 5 0 96) 4, .ordinary (.core (.mul false 12 22 5)),
    scalarOp (.add 12 12 19) 2, scalarOp (.add 10 9 21) 4, scalarOp (.add 11 0 2) 2]

def callMultiply : Op :=
  .ordinary (.core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvMultiplyDelta - riscvMultiplyOffset))))))

def count : List Op :=
  [scalarOp (.addi 20 20 1) 2, scalarOp (.addi 5 0 6) 2, scalarOp (.branch .ltu 20 5 (-84#64)) 4]

def code : List Op := capture ++ addresses ++ copySetup ++ copy ++ readyNegate ++ [callNegate] ++ readyMultiply ++
  [callMultiply] ++ count ++ ((callerLeave 96).map (fun op => .ordinary (.core op)))

set_option maxRecDepth 16000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

def run (code : List Op) (s : CPU) := code.foldl (fun state insn => insn.step state) s

theorem run_append (a b : List Op) (s : CPU) : run (a ++ b) s = run b (run a s) :=
  List.foldl_append

end Crypto.BlsFp12Frobenius.RISCV64
