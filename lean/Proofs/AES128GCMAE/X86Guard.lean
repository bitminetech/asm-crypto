import Proofs.AES128GCMAE.OtherCode
import Proofs.AES128GCMAE.Capacity

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

def subtractHeader : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 40#64), 4⟩
def checkCapacity : Instr := ⟨.jcc .b 0x1cb#64, 6⟩
def compareCount : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r15), 3⟩
def checkCount : Instr := ⟨.jcc .b 0x1c2#64, 6⟩

theorem guard_bound :
    let program := decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions
    instructionAt program 0x2d = some subtractHeader ∧ instructionAt program 0x31 = some checkCapacity ∧
    instructionAt program 0x37 = some compareCount ∧ instructionAt program 0x3a = some checkCount := by
  decide +kernel

private theorem sub_step (s : Cpu) (live : s.ms = none) :
    step subtractHeader s = {s with
      regs := s.regs.set .rcx (s.regs.get .rcx - 40#64)
      flags := Flags.sub .q (s.regs.get .rcx) 40#64 s.flags
      rip := s.rip + 4#64} := by
  simp [subtractHeader, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.subResult, Value.writeView]

private theorem cmp_step (s : Cpu) (live : s.ms = none) :
    step compareCount s = {s with
      flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .r15) s.flags, rip := s.rip + 3#64} := by
  simp [compareCount, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setRip, Cpu.setFlags]

private theorem branch_step (s : Cpu) (disp : Val) (live : s.ms = none)
    (valid : canonical (s.rip + 6#64 + disp) = true) :
    step ⟨.jcc .b disp, 6⟩ s = {s with rip := if s.flags.cf then s.rip + 6#64 + disp else s.rip + 6#64} := by
  cases cf : s.flags.cf <;> simp [step, Cpu.stopped, live, Cc.eval, cf, Cpu.setRipChecked, Cpu.setRip]
  simp_all

def runGuard (s : Cpu) : Cpu :=
  let checked := step checkCapacity (step subtractHeader s)
  if checked.rip = s.rip + 10#64 then step checkCount (step compareCount checked) else checked

theorem capacity_branch_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 0x1d5#64) = true) :
    let out := step checkCapacity (step subtractHeader s)
    out.rip = (if (s.regs.get .rcx).toNat < 40 then s.rip + 0x1d5#64 else s.rip + 10#64) ∧ out.ms = none := by
  let sub := step subtractHeader s
  have running : sub.ms = none := by simp [sub, sub_step s live, live]
  have canonicalBranch : canonical (sub.rip + 6#64 + 0x1cb#64) = true := by
    simpa [sub, sub_step s live, BitVec.add_assoc] using target
  change (step ⟨.jcc .b 0x1cb#64, 6⟩ sub).rip = _ ∧ (step ⟨.jcc .b 0x1cb#64, 6⟩ sub).ms = none
  rw [branch_step sub _ running canonicalBranch]
  exact ⟨by simp [sub, sub_step s live, Flags.sub, Flags.subCF, Value.uval, BitVec.add_assoc], running⟩

set_option maxRecDepth 8192 in
theorem guard_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 0x1d5#64) = true) :
    let out := runGuard s
    out.rip = (if (s.regs.get .rcx).toNat < 40 + (s.regs.get .r15).toNat then
      s.rip + 0x1d5#64 else s.rip + 19#64) ∧ out.mem = s.mem ∧ out.ms = none ∧
      (∀ reg, reg ≠ .rcx → out.regs.get reg = s.regs.get reg) ∧ out.flags.df = s.flags.df := by
  let a := step subtractHeader s
  have alive : a.ms = none := by simp [a, sub_step s live, live]
  have canonicalA : canonical (a.rip + 6#64 + 0x1cb#64) = true := by
    simpa [a, sub_step s live, BitVec.add_assoc] using target
  let b := step checkCapacity a
  have b_eq : b = {a with rip := if (s.regs.get .rcx).toNat < 40 then s.rip + 0x1d5#64 else s.rip + 10#64} := by
    change step ⟨.jcc .b 0x1cb#64, 6⟩ a = _
    rw [branch_step a _ alive canonicalA]
    simp [a, sub_step s live, Flags.sub, Flags.subCF, Value.uval, BitVec.add_assoc]
  have bLive : b.ms = none := by simpa [b_eq] using alive
  let c := step compareCount b
  have cLive : c.ms = none := by simpa [c, cmp_step b bLive] using bLive
  change let out := if b.rip = s.rip + 10#64 then step checkCount c else b
    out.rip = _ ∧ out.mem = s.mem ∧ out.ms = none ∧
      (∀ reg, reg ≠ .rcx → out.regs.get reg = s.regs.get reg) ∧ out.flags.df = s.flags.df
  dsimp only
  have resultSize := capacity_guard (s.regs.get .rcx) (s.regs.get .r15)
  have apart : s.rip + 0x1d5#64 ≠ s.rip + 10#64 :=
    fun eq => (by decide : 0x1d5#64 ≠ 10#64) ((BitVec.add_right_inj s.rip).mp eq)
  have preserved (reg : GPR) (other : reg ≠ .rcx) :
      (s.regs.set .rcx (s.regs.get .rcx - 40#64)).get reg = s.regs.get reg :=
    Regs.get_set_ne _ _ _ _ other.symm
  by_cases short : (s.regs.get .rcx).toNat < 40
  · have required := resultSize.mp (.inl short)
    simp [b_eq, a, sub_step s live, short, required, apart, live, Flags.sub, Flags.fromResult] <;> exact preserved
  · have canonicalC : canonical (c.rip + 6#64 + 0x1c2#64) = true := by
      simpa [c, cmp_step b bLive, b_eq, short, BitVec.add_assoc] using target
    rw [checkCount, branch_step _ _ cLive canonicalC]
    by_cases count : (s.regs.get .rcx - 40#64).toNat < (s.regs.get .r15).toNat
    · have required := resultSize.mp (.inr count)
      simp [-BitVec.toNat_sub, c, cmp_step b bLive, b_eq, a, sub_step s live,
        Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, short, count, required, live, BitVec.add_assoc] <;> exact preserved
    · have required : ¬ (s.regs.get .rcx).toNat < 40 + (s.regs.get .r15).toNat :=
        fun below => (resultSize.mpr below).elim short count
      simp [-BitVec.toNat_sub, c, cmp_step b bLive, b_eq, a, sub_step s live,
        Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, short, count, required,
        live, BitVec.add_assoc] <;> exact preserved

end Crypto.AES128GCMAE.X86_64
