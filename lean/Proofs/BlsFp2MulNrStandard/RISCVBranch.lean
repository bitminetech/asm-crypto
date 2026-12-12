import Proofs.BlsFp2MulNrStandard.RISCVFrame

namespace Crypto.BlsFp2MulNrStandard.RISCV64
set_option maxRecDepth 8192

open Crypto.RISCV64 (CPU Reg reg_put)
open Crypto.X25519.Add (Word)
open Crypto.AES128CTR.RISCV64 (Op)

def childBase (base : Word) (hi : Bool) : Word := base + BitVec.ofInt 64 (scalarDelta hi)

def callOffset (hi : Bool) : Nat := if hi then 34 else 22
def resume (base : Word) (hi : Bool) : Word := base + BitVec.ofNat 64 (callOffset hi + 4)

def invoked (base : Word) (hi : Bool) (s : CPU) : CPU :=
  {s.put 1#5 (resume base hi) with pc := childBase base hi}

theorem branch_effect (base : Word) (hi : Bool) (s : CPU)
    (atBranch : s.pc = base + BitVec.ofNat 64 (callOffset hi)) :
    (branch hi (callOffset hi)).step s = invoked base hi s := by
  cases hi <;>
    simp [branch, callOffset, atBranch, invoked, resume, childBase, scalarDelta, Image.riscvSubDelta, Image.riscvAddDelta, BitVec.add_assoc,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]

private theorem reg_pc (s : CPU) (pc : Word) (r : Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := by cases s; rfl

theorem branch_link (base : Word) (hi : Bool) (s : CPU) :
    (invoked base hi s).reg 1#5 = resume base hi := by
  unfold invoked
  rw [reg_pc, reg_put]
  simp

theorem branch_preserves_reg (base : Word) (hi : Bool) (s : CPU) (r : Reg) (other : r ≠ 1#5) :
    (invoked base hi s).reg r = s.reg r := by
  unfold invoked
  rw [reg_pc, reg_put]
  by_cases isZero : r = 0#5
  · simp [isZero, Crypto.RISCV64.CPU.reg]
  · simp [isZero, other]

end Crypto.BlsFp2MulNrStandard.RISCV64
