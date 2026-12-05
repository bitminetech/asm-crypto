import Proofs.KzgFrInverse.X86Control
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

def selectLimb : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 6#8), 4⟩
def tableOperand : Ea := { base := some .rbp, index := some .rcx, scale := .s8 }
def tableLoad : Instr := ⟨.mov .q (.reg .rax) (.mem tableOperand), 5⟩
def exponentPrefix : List Instr := [move .rcx .r12, selectLimb, tableLoad, move .rcx .r12]

theorem table_places :
    [powerAt 0x83, powerAt 0x86, powerAt 0x8a, powerAt 0x8f] = exponentPrefix.map some ∧
      [powerAt 0xb2, powerAt 0xb5, powerAt 0xb9, powerAt 0xbe] = exponentPrefix.map some := by
  decide +kernel

def tableAddress (s : Cpu) (i : Nat) : Val :=
  s.regs.get .rbp + BitVec.ofNat 64 (8 * (i / 64))

theorem select_limb_effect (s : Cpu) (live : s.ms = none) :
    let out := step selectLimb s
    out.regs.get .rcx = s.regs.get .rcx >>> 6 ∧ out.rip = s.rip + 4#64 ∧
      out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [selectLimb, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc_q, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne]

theorem load_effect (s : Cpu) (live : s.ms = none) :
    step tableLoad s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rbp + s.regs.get .rcx * 8#64))
      rip := s.rip + 5#64} := by
  rw [tableLoad, step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.readMem, Cpu.setReg, Cpu.setRip, Value.writeView_q, tableOperand, Ea.addr, Ea.offset, Scale.toVal]

theorem exponent_prefix (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    let out := execute exponentPrefix s
    out.rip = s.rip + 15#64 ∧ out.regs.get .rcx = BitVec.ofNat 64 i.val ∧
      out.regs.get .rax = s.mem.readSize .q (tableAddress s i.val) ∧ out.ms = none ∧ out.mem = s.mem ∧
      out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .rbp = s.regs.get .rbp := by
  let a := step (move .rcx .r12) s
  let j := step selectLimb a
  let l := step tableLoad j
  have hA := move_effect s .rcx .r12 live
  have liveA : a.ms = none := (congrArg Cpu.ms hA).trans live
  obtain ⟨limb, pcJ, countJ, tableJ, memJ, liveJ⟩ := select_limb_effect a liveA
  have jLimb : j.regs.get .rcx = BitVec.ofNat 64 (i.val / 64) := by
    have aCount : a.regs.get .rcx = BitVec.ofNat 64 i.val := by
      change (step (move .rcx .r12) s).regs.get .rcx = _
      rw [hA, Regs.get_set_same, index]
    rw [limb, aCount]
    apply BitVec.eq_of_toNat_eq
    have fit : i.val < 2 ^ 64 := by have := i.isLt; omega
    have fitLimb : i.val / 64 < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt fitLimb]
  have aMem : a.mem = s.mem := by rw [show a = _ from hA]
  have memory : j.mem = s.mem := memJ.trans aMem
  have tableA : a.regs.get .rbp = s.regs.get .rbp := by
    change (step (move .rcx .r12) s).regs.get .rbp = _
    rw [hA, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbp)]
  have address : j.regs.get .rbp + j.regs.get .rcx * 8#64 = tableAddress s i.val := by
    rw [tableJ, jLimb, tableA]
    change s.regs.get .rbp + BitVec.ofNat 64 (i.val / 64) * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  have fetched := load_effect j liveJ
  have value : l.regs.get .rax = s.mem.readSize .q (tableAddress s i.val) := by
    change (step tableLoad j).regs.get .rax = _
    rw [fetched, Regs.get_set_same, memory, address]
  have count : l.regs.get .r12 = BitVec.ofNat 64 i.val := by
    change (step tableLoad j).regs.get .r12 = _
    rw [fetched, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12), countJ]
    change (step (move .rcx .r12) s).regs.get .r12 = _
    rw [hA, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12), index]
  have lLive : l.ms = none := (congrArg Cpu.ms fetched).trans liveJ
  dsimp only
  change (step (move .rcx .r12) l).rip = _ ∧ (step (move .rcx .r12) l).regs.get .rcx = _ ∧
    (step (move .rcx .r12) l).regs.get .rax = _ ∧ (step (move .rcx .r12) l).ms = _ ∧
    (step (move .rcx .r12) l).mem = _ ∧ (step (move .rcx .r12) l).regs.get .r12 = _ ∧
    (step (move .rcx .r12) l).regs.get .rbp = _
  rw [move_effect _ _ _ lLive, Regs.get_set_same,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rax),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbp), count]
  have tableL : l.regs.get .rbp = s.regs.get .rbp := by
    change (step tableLoad j).regs.get .rbp = _
    rw [fetched, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp), tableJ, tableA]
  refine ⟨?_, rfl, value, lLive, (congrArg Cpu.mem fetched).trans memory, index.symm, tableL⟩
  change (step tableLoad j).rip + 3#64 = _
  rw [fetched]
  change j.rip + 5#64 + 3#64 = _
  rw [pcJ, show a.rip = s.rip + 3#64 from congrArg Cpu.rip hA]
  simp only [BitVec.add_assoc]
  rfl

end Crypto.Kzg.FrInverse.X86_64
