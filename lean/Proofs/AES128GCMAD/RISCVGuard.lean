import Proofs.AES128GCMAD.Code
import Reference.AES128GCMAD

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

private def branch (left right : Reg) (offset : Addr) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar (.branch .ltu left right offset) 4)

private def subtract (dst rhs : Reg) : Op :=
  .core (.core (.core (.sub dst dst rhs false)))

def checkSealed : Op := branch 22#5 6#5 0x22e#64
def subtractTag : Op := subtract 22#5 6#5
def checkCapacity : Op := branch 5#5 6#5 0x21e#64
def subtractHeader : Op := subtract 5#5 6#5
def checkCount : Op := branch 5#5 22#5 0x216#64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem guard_layout :
    let program := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions
    instructionAt program 0x4a = some checkSealed ∧ instructionAt program 0x4e = some subtractTag ∧
    instructionAt program 0x5a = some checkCapacity ∧ instructionAt program 0x5e = some subtractHeader ∧
    instructionAt program 0x62 = some checkCount := by
  decide +kernel

theorem branch_step (s : CPU) (left right : Reg) (offset : Addr) :
    (branch left right offset).step s =
      if (s.reg left).toNat < (s.reg right).toNat then {s with pc := s.pc + offset} else s.advance 4 := by
  simp [branch, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, BitVec.ult]

private theorem subtract_step (s : CPU) (dst rhs : Reg) :
    (subtract dst rhs).step s = (s.advance 4).put dst (s.reg dst - s.reg rhs) := rfl

def sealedGuard (s : CPU) : CPU :=
  let checked := checkSealed.step s
  if checked.pc = s.pc + 4#64 then subtractTag.step checked else checked

theorem sealed_guard_effect (s : CPU) (tag : s.reg 6#5 = 16#64) :
    sealedGuard s = if (s.reg 22#5).toNat < 16 then {s with pc := s.pc + 0x22e#64}
      else (s.advance 8).put 22#5 (s.reg 22#5 - 16#64) := by
  have branchResult : checkSealed.step s =
      if (s.reg 22#5).toNat < 16 then {s with pc := s.pc + 0x22e#64} else s.advance 4 := by
    simp only [checkSealed, branch_step, tag, BitVec.reduceToNat]
  have distinct : s.pc + 0x22e#64 ≠ s.pc + 4#64 :=
    fun h => (by decide : 0x22e#64 ≠ 4#64) ((BitVec.add_right_inj s.pc).mp h)
  change (let checked := checkSealed.step s
    if checked.pc = s.pc + 4#64 then (subtract 22#5 6#5).step checked else checked) = _
  rw [branchResult]
  by_cases short : (s.reg 22#5).toNat < 16
  · simp only [if_pos short, distinct, if_false]
  · simp only [if_neg short, Crypto.RISCV64.pc_advance, eq_self, if_true, subtract_step,
      Crypto.RISCV64.reg_advance, tag]
    simp [Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

@[local simp] private theorem reg_pc (s : CPU) (pc : Addr) (r : Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := rfl

def capacityGuard (s : CPU) : CPU :=
  let checked := checkCapacity.step s
  if checked.pc = s.pc + 4#64 then checkCount.step (subtractHeader.step checked) else checked

set_option maxRecDepth 2000 in
theorem capacity_guard_effect (s : CPU) (header : s.reg 6#5 = 24#64) :
    let out := capacityGuard s
    out.pc = (if (s.reg 5#5).toNat < 24 + (s.reg 22#5).toNat then s.pc + 0x21e#64 else s.pc + 12#64) ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 := by
  have apart : s.pc + 0x21e#64 ≠ s.pc + 4#64 :=
    fun h => (by decide : 0x21e#64 ≠ 4#64) ((BitVec.add_right_inj s.pc).mp h)
  have firstBranch : checkCapacity.step s =
      if (s.reg 5#5).toNat < 24 then {s with pc := s.pc + 0x21e#64} else s.advance 4 := by
    simp only [checkCapacity, branch_step, header, BitVec.reduceToNat]
  have nextBranch : (s.advance 4).pc = s.pc + 4#64 := rfl
  dsimp only [capacityGuard]
  rw [firstBranch]
  by_cases smallHeader : (s.reg 5#5).toNat < 24
  · have small : (s.reg 5#5).toNat < 24 + (s.reg 22#5).toNat := by omega
    simp only [if_pos smallHeader, if_pos small, apart, if_false]
    simp
  · have enoughHeader : 24 ≤ (s.reg 5#5).toNat := Nat.le_of_not_gt smallHeader
    have size : ((s.reg 5#5 - 24#64).toNat < (s.reg 22#5).toNat) ↔
        (s.reg 5#5).toNat < 24 + (s.reg 22#5).toNat := by
      rw [BitVec.toNat_sub_of_le enoughHeader]
      simp only [BitVec.reduceToNat]
      omega
    simp only [if_neg smallHeader, nextBranch, eq_self, if_true, subtractHeader, subtract_step,
      Crypto.RISCV64.reg_advance, header, checkCount, branch_step]
    by_cases short : (s.reg 5#5).toNat < 24 + (s.reg 22#5).toNat
    · have reduced := size.mpr short
      simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
        if_pos short]
      simp (config := {decide := true}) [-BitVec.toNat_sub, reduced, BitVec.add_assoc]
      simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
        Crypto.RISCV64.CPU.advance]
    · have reduced : ¬(s.reg 5#5 - 24#64).toNat < (s.reg 22#5).toNat := fun h => short (size.mp h)
      simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
        if_neg short]
      simp (config := {decide := true}) [-BitVec.toNat_sub, reduced, BitVec.add_assoc]

end Crypto.AES128GCMAD.RISCV64
