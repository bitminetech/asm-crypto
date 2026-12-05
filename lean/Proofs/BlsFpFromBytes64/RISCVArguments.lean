import Proofs.BlsFpFromBytes64.RISCVInvocation

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)

inductive Stage where
  | low
  | high
  | sum

def Stage.arguments : Stage → List Op
  | .low => lowArguments
  | .high => highArguments
  | .sum => addArguments

def Stage.setupOffset : Stage → Nat
  | .low => 658
  | .high => 678
  | .sum => 694

def Stage.callOffset : Stage → Nat
  | .low => 674
  | .high => 690
  | .sum => 700

def Stage.callee : Stage → Image
  | .low | .high => .mul
  | .sum => .add

def Stage.delta : Stage → Int
  | .low | .high => riscvMulDelta
  | .sum => riscvAddDelta

def Stage.call (i : Stage) : Op := callAt i.delta i.callOffset

def Stage.values (i : Stage) (base : Addr) (s : CPU) : Addr × Addr × Addr :=
  match i with
  | .low => (s.reg 2 + 96#64, s.reg 2, (tableRegion base .radixSquared).base)
  | .high => (s.reg 2, s.reg 2 + 48#64, (tableRegion base .radixCubed).base)
  | .sum => (s.reg 9, s.reg 2 + 96#64, s.reg 2)

structure Prepared (i : Stage) (base : Addr) (s t : CPU) : Prop where
  output : t.reg 10 = (i.values base s).1
  left : t.reg 11 = (i.values base s).2.1
  right : t.reg 12 = (i.values base s).2.2
  stack : t.reg 2 = s.reg 2
  saved : t.reg 9 = s.reg 9
  memory : t.mem = s.mem
  pc : t.pc = base + BitVec.ofNat 64 i.callOffset

@[local simp] private theorem rebuild_register (s : CPU) (p : Addr) (m : Arm64.Memory) (r : Reg) :
    (CPU.mk p s.regs m).reg r = s.reg r := rfl

@[local simp] private theorem value_at_zero (s : CPU) : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem arguments_effect (i : Stage) (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 i.setupOffset) :
    Prepared i base s (execute i.arguments s) := by
  cases i <;> constructor <;>
    simp (config := {decide := true}) [Stage.arguments, Stage.values, Stage.setupOffset, Stage.callOffset,
      tableRegion, lowArguments, highArguments, addArguments, execute, Crypto.X25519.Add.RISCV64.scalar,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, Crypto.RISCV64.reg_put,
      BitVec.add_assoc, BitVec.reduceAdd, pc]

def stateArgs (i : Stage) (s : CPU) : CPU := execute i.arguments s
def entered (i : Stage) (s : CPU) : CPU := i.call.step (stateArgs i s)

theorem entered_link (i : Stage) (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 i.setupOffset) :
    (entered i s).pc = i.callee.address base ∧
      (entered i s).reg 1 = base + BitVec.ofNat 64 (i.callOffset + 4) := by
  have prep := arguments_effect i base s pc
  have cursor : (stateArgs i s).pc = base + BitVec.ofNat 64 i.callOffset := prep.pc
  have delta : BitVec.ofNat 64 i.callOffset + BitVec.ofInt 64 (i.delta - i.callOffset) =
      BitVec.ofInt 64 i.delta := by cases i <;> decide +kernel
  constructor
  · change (stateArgs i s).pc + BitVec.ofInt 64 (i.delta - i.callOffset) = _
    rw [cursor, BitVec.add_assoc, delta]
    cases i <;> rfl
  · change ((stateArgs i s).put 1 ((stateArgs i s).pc + 4#64)).reg 1 = _
    simp [Crypto.RISCV64.reg_put, cursor, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFpFromBytes64.RISCV64
