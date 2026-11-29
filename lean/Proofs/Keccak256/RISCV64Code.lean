import Proofs.Keccak256.Code
import Proofs.HMACSHA256.RISCV64Code

namespace Crypto.Keccak256.RISCV64

open Crypto.HMACSHA256
open Crypto.RISCV64 (Addr Reg CPU)

inductive Op where
  | core (instruction : HMACSHA256.RISCV64.Op)
  | xorImmediate (destination source : Reg) (immediate : Addr)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core i => i.width
  | .xorImmediate .. => 4

def Op.step (instr : Op) (cpu : CPU) : CPU :=
  match instr with
  | .core i => i.step cpu
  | .xorImmediate dst src imm => (cpu.advance 4).put dst (cpu.reg src ^^^ imm)

private def field (word lsb width : Nat) : Nat := (word >>> lsb) % 2 ^ width

def decodeChunk (bytes : Array UInt8) : Option Op := do
  let routine : Routine := ⟨0, bytes⟩
  if let some word := routine.readLittle 0 4 then
    if word % 128 = 0x13 ∧ field word 12 3 = 4 then
      let reg (i : Nat) := BitVec.ofNat 5 (field word i 5)
      return .xorImmediate (reg 7) (reg 15) ((BitVec.ofNat 12 (field word 20 12)).signExtend 64)
  return .core (← HMACSHA256.RISCV64.decodeAtBound routine 0 bytes.size)

def decoded : Option (List (Nat × Op)) := decodeSequence decodeChunk Op.width codeBytes 0 instructions

def decodeAt := instructionAt decoded

def instructionFlow (offset : Nat) (op : Op) : Option Flow := do
  let target (d : Addr) := (offset : Int) + d.toInt
  match op with
    | .core (.scalar ⟨.branch _ _ _ d, _⟩) => some (.branch (target d))
    | .core (.scalar ⟨.jump d, _⟩) => some (.jump (target d))
    | .core (.scalar ⟨.ret, _⟩) => some .ret
    | .core (.jal ..) => none
    | _ => some .next

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem layout : leafLayout decoded instructionFlow 0x558 = true := by decide +kernel

end Crypto.Keccak256.RISCV64
