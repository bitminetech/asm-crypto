import Proofs.BlsG2Compress.RISCVCode
import Proofs.BlsFp6Mul.RISCVCode
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def execute (code : List Op) (s : Crypto.RISCV64.CPU) := code.foldl (fun a i => i.step a) s

theorem execute_append (first rest : List Op) (s : Crypto.RISCV64.CPU) :
    execute (first ++ rest) s = execute rest (execute first s) := List.foldl_append

theorem lift_execute (ops : List Crypto.Poly1305.RISCV64.Op) (s : Crypto.RISCV64.CPU) :
    execute (ops.map Op.core) s = Crypto.Poly1305.RISCV64.execute ops s := by
  unfold execute Crypto.Poly1305.RISCV64.execute
  rw [List.foldl_map]
  rfl

def insn (op : Crypto.RISCV64.Op) (len : Nat) : Op := .core (scalar op len)

def capture : List Op := (callerEnter 208).map Op.core ++ [move 9 10, move 18 11]

def scanStart : List Op := [insn (.addi 29 9 192) 4, insn (.addi 7 0 12) 2, insn (.addi 5 0 0) 2]

def scanBody : List Op :=
  [insn (.load .double 6 29 0) 4, insn (.or 5 5 6) 4, insn (.addi 29 29 8) 2,
   insn (.addi 7 7 (-1#64)) 2, insn (.branch .ne 7 0 (-12#64)) 4]

def mark : List Op := [.setIfZero 19 5, insn (.slli 19 19 6) 2, insn (.addi 19 19 128) 4]

def head : List Op := capture ++ scanStart ++ scanBody ++ mark

inductive Callee where
  | affine | toHigh | toLow | signBit
  deriving DecidableEq

def Callee.offset : Callee → Nat
  | .affine => 70
  | .toHigh => 78
  | .toLow => 88
  | .signBit => 96

def Callee.delta : Callee → Int
  | .affine => riscvAffineDelta
  | .toHigh | .toLow => riscvToBytesDelta
  | .signBit => riscvSignBitDelta

def Callee.arguments : Callee → List Op
  | .affine => [move 10 9, move 11 2]
  | .toHigh => [address 10 2 48, move 11 18]
  | .toLow => [move 10 2, insn (.addi 11 18 48) 4]
  | .signBit => [address 10 2 96, address 11 2 192]

def Callee.call (r : Callee) : Op := .core (.core (.core (.jal 1 (BitVec.ofInt 64 (r.delta - r.offset)))))

def Callee.segment (r : Callee) : List Op := r.arguments ++ [r.call]

def emit : List Op :=
  [insn (.load .double 5 2 192) 2, insn (.load .byte 6 18 0) 4,
   insn (.or 6 6 19) 4, insn (.slli 5 5 5) 2,
   insn (.or 6 6 5) 4, insn (.store .byte 6 18 0) 4]

def finish : List Op := insn (.addi 10 0 0) 2 :: (callerLeave 208).map Op.core

def program : List Op := head ++ Callee.affine.segment ++ Callee.toHigh.segment ++ Callee.toLow.segment ++ Callee.signBit.segment ++ emit ++ finish

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem exact_program : riscvInstructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.BlsG2Compress.RISCV64
