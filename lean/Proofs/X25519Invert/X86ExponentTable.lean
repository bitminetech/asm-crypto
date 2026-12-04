import Proofs.X25519Invert.X86ExponentBranch

namespace Crypto.X25519.Invert.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

def selectLimb : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 6#8), 4⟩
def tableBase : Instr := ⟨.lea .q .rdx {ripRel := true, disp := 0x411#64}, 7⟩
def tableOperand : Ea := {base := some .rdx, index := some .rax, scale := .s8}
def tableLoad : Instr := ⟨.mov .q (.reg .rax) (.mem tableOperand), 4⟩
def countMove : Instr := ⟨.mov .d (.reg .rcx) (.reg .r12), 3⟩
def tablePrefix : List Instr := [move .rax .r12, selectLimb, tableBase, tableLoad, countMove]

theorem table_prefix_decodes :
    [decodeAt 0x71, decodeAt 0x74, decodeAt 0x78, decodeAt 0x7f, decodeAt 0x83] = tablePrefix.map some := by
  decide +kernel

def tableAddress (s : Cpu) (i : Nat) : Val := s.rip + 0x41f#64 + BitVec.ofNat 64 (8 * (i / 64))

theorem select_limb_effect (s : Cpu) (live : s.ms = none) :
    let out := step selectLimb s
    out.regs.get .rax = s.regs.get .rax >>> 6 ∧ out.rip = s.rip + 4#64 ∧
      out.regs.get .r12 = s.regs.get .r12 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [selectLimb, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc_q, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne]

theorem base_effect (s : Cpu) (live : s.ms = none) :
    step tableBase s = {s with regs := s.regs.set .rdx (s.rip + 7#64 + 0x411#64), rip := s.rip + 7#64} := by
  rw [tableBase, step_lea _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, Value.writeView_q, Ea.addr, Ea.offset, BitVec.add_comm]

theorem load_effect (s : Cpu) (live : s.ms = none) :
    step tableLoad s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdx + s.regs.get .rax * 8#64))
      rip := s.rip + 4#64} := by
  rw [tableLoad, step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.readMem, Cpu.setReg, Cpu.setRip, Value.writeView_q, tableOperand, Ea.addr, Ea.offset, Scale.toVal]

theorem count_effect (s : Cpu) (live : s.ms = none) (fits : Value.trunc .d (s.regs.get .r12) = s.regs.get .r12) :
    step countMove s = {s with regs := s.regs.set .rcx (s.regs.get .r12), rip := s.rip + 3#64} := by
  rw [countMove, step_mov_reg_reg _ _ _ live]
  simp [Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, fits]

theorem table_prefix (s : Cpu) (i : Fin 255) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    let out := execute tablePrefix s
    out.rip = s.rip + 21#64 ∧ out.regs.get .rcx = BitVec.ofNat 64 i.val ∧
      out.regs.get .rax = s.mem.readSize .q (tableAddress s i.val) ∧ out.ms = none ∧ out.mem = s.mem := by
  let a := step (move .rax .r12) s
  let j := step selectLimb a
  let d := step tableBase j
  let loaded := step tableLoad d
  have hA := move_effect s .rax .r12 live
  have liveA : a.ms = none := (congrArg Cpu.ms hA).trans live
  obtain ⟨limb, pcJ, countJ, memJ, liveJ⟩ := select_limb_effect a liveA
  have jLimb : j.regs.get .rax = BitVec.ofNat 64 (i.val / 64) := by
    have bitIndex : a.regs.get .rax = BitVec.ofNat 64 i.val := by
      change (step (move .rax .r12) s).regs.get .rax = _
      rw [hA, Regs.get_set_same, index]
    rw [limb, bitIndex]
    apply BitVec.eq_of_toNat_eq
    have fit : i.val < 2^64 := by have := i.isLt; omega
    have fitLimb : i.val / 64 < 2^64 := by omega
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt fitLimb]
  have dPC : d.rip = s.rip + 14#64 := by
    change (step tableBase j).rip = _
    rw [base_effect j liveJ, show j.rip = a.rip + 4 from pcJ, show a.rip = s.rip + 3 from congrArg Cpu.rip hA]
    simp only [BitVec.add_assoc]
    rfl
  have aMem : a.mem = s.mem := by rw [show a = _ from hA]
  have dMem : d.mem = s.mem := (congrArg Cpu.mem (base_effect j liveJ)).trans (memJ.trans aMem)
  have dLive : d.ms = none := (congrArg Cpu.ms (base_effect j liveJ)).trans liveJ
  have dAddr : d.regs.get .rdx + d.regs.get .rax * 8#64 = tableAddress s i.val := by
    have same : d.regs.get .rdx = d.rip + 0x411#64 := by
      change (step tableBase j).regs.get .rdx = (step tableBase j).rip + _
      rw [base_effect j liveJ, Regs.get_set_same]
    have keep : d.regs.get .rax = j.regs.get .rax := by
      change (step tableBase j).regs.get .rax = _
      rw [base_effect j liveJ, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rax)]
    rw [same, dPC, keep, jLimb, ← show BitVec.ofNat 64 8 = 8#64 by rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
    exact congrArg (fun z => z + BitVec.ofNat 64 (8 * (i.val / 64))) (BitVec.add_assoc ..)
  have effect := load_effect d dLive
  have lCount : loaded.regs.get .r12 = BitVec.ofNat 64 i.val := by
    change (step tableLoad d).regs.get .r12 = _
    rw [effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)]
    change (step tableBase j).regs.get .r12 = _
    rw [base_effect j liveJ, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .r12), countJ]
    change (step (move .rax .r12) s).regs.get .r12 = _
    rw [hA, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12), index]
  have fits : Value.trunc .d (loaded.regs.get .r12) = loaded.regs.get .r12 := by
    rw [lCount]
    have checked : ∀ j : Fin 255, Value.trunc .d (BitVec.ofNat 64 j.val) = BitVec.ofNat 64 j.val := by decide +kernel
    exact checked i
  have lLive : loaded.ms = none := (congrArg Cpu.ms effect).trans dLive
  change (step countMove loaded).rip = _ ∧ (step countMove loaded).regs.get .rcx = _ ∧
    (step countMove loaded).regs.get .rax = _ ∧ (step countMove loaded).ms = _ ∧ (step countMove loaded).mem = _
  rw [count_effect loaded lLive fits, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rax), lCount]
  refine ⟨?_, rfl, ?_, lLive, (congrArg Cpu.mem effect).trans dMem⟩
  · change loaded.rip + 3#64 = _
    change (step tableLoad d).rip + 3#64 = _
    rw [effect]
    change d.rip + 4#64 + 3#64 = _
    rw [dPC]
    simp only [BitVec.add_assoc]
    rfl
  · change (step tableLoad d).regs.get .rax = _
    rw [effect, Regs.get_set_same, dAddr, dMem]

end Crypto.X25519.Invert.X86_64
