import Proofs.AES128GCMAE.OtherCode
import Proofs.AES128GCMAE.Capacity

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

def checkCapacity : Op := .core (Crypto.Poly1305.RISCV64.scalar (.branch .ltu 5#5 6#5 0x1f4#64) 4)
def subtractHeader : Op := .core (.core (.core (.sub 5#5 5#5 6#5)))
def checkCount : Op := .core (Crypto.Poly1305.RISCV64.scalar (.branch .ltu 5#5 22#5 0x1ec#64) 4)

set_option maxRecDepth 8192 in
theorem guard_bound :
    let program := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions
    instructionAt program 0x50 = some checkCapacity ∧
      instructionAt program 0x54 = some subtractHeader ∧ instructionAt program 0x58 = some checkCount := by
  decide +kernel

def runGuard (s : CPU) : CPU :=
  let checked := checkCapacity.step s
  if checked.pc = s.pc + 4#64 then checkCount.step (subtractHeader.step checked) else checked

set_option maxRecDepth 10000 in
theorem guard_effect (s : CPU) (header : s.reg 6#5 = 40#64) :
    let out := runGuard s
    out.pc = (if (s.reg 5#5).toNat < 40 + (s.reg 22#5).toNat then s.pc + 0x1f4#64 else s.pc + 12#64) ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 := by
  have apart : s.pc + 0x1f4#64 ≠ s.pc + 4#64 :=
    fun eq => (by decide : 0x1f4#64 ≠ 4#64) ((BitVec.add_right_inj s.pc).mp eq)
  have firstBranch : checkCapacity.step s =
      if (s.reg 5#5).toNat < 40 then {s with pc := s.pc + 0x1f4#64} else s.advance 4 := by
    simp [checkCapacity, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, BitVec.ult, header]
  have condition := capacity_guard (s.reg 5#5) (s.reg 22#5)
  dsimp only [runGuard]
  rw [firstBranch]
  by_cases short : (s.reg 5#5).toNat < 40
  · have below := condition.mp (.inl short)
    simp only [short, if_true, if_pos below, apart, if_false]
    exact ⟨True.intro, True.intro, rfl, rfl⟩
  · have condition' : ((s.reg 5#5 - 40#64).toNat < (s.reg 22#5).toNat) ↔
        (s.reg 5#5).toNat < 40 + (s.reg 22#5).toNat := by
      simpa only [short, false_or] using condition
    have fall : (s.advance 4).pc = s.pc + 4#64 := rfl
    simp only [if_neg short, fall, eq_self, if_true]
    by_cases count : (s.reg 5#5 - 40#64).toNat < (s.reg 22#5).toNat
    · have below := condition'.mp count
      simp (config := {decide := true}) [-BitVec.toNat_sub, below, count,
        subtractHeader, checkCount, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
        BitVec.ult, header, BitVec.add_assoc]
      simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]
    · have enough : ¬ (s.reg 5#5).toNat < 40 + (s.reg 22#5).toNat := fun below => count (condition'.mpr below)
      simp (config := {decide := true}) [-BitVec.toNat_sub, enough, count,
        subtractHeader, checkCount, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken,
        BitVec.ult, header, BitVec.add_assoc]

end Crypto.AES128GCMAE.RISCV64
