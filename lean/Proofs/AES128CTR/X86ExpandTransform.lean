import Proofs.AES128CTR.X86ExpandWord
import Proofs.AES128CTR.SubWord

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read32)

def expandReadAndTest (s : Cpu) : Cpu := execute [expandPrev, expandTest, expandSkip] s

private theorem expansion_test_effect (s : Cpu) (live : s.ms = none) :
    step expandTest s = {s with
      flags := Flags.logic .q (s.regs.get .r12 &&& 3#64) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 7#64} := by
  simp [expandTest, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Value.trunc_q, Cpu.undefBit, Cpu.setFlags, Cpu.setRip]
  rfl

private theorem expand_skip_condition (n : Fin 40) (flags : Flags) (oracle : Bool) :
    Cc.ne.eval (Flags.logic .q (BitVec.ofNat 64 (n.val + 4) &&& 3#64) oracle flags) =
      decide (n.val % 4 ≠ 0) := by
  fin_cases n <;> simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]

theorem expand_read_and_test_effect (base : Val) (s : Cpu) (n : Fin 40)
    (live : s.ms = none) (pc : s.rip = expandPC base 0x34)
    (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 4)) (skip : canonical (expandPC base 0xf3) = true) :
    let out := expandReadAndTest s
    out.regs.get .r14 = Value.trunc .d (s.mem.readSize .d (expandWordAddress s (-4#64))) ∧
    (∀ r, r ≠ .r14 → out.regs.get r = s.regs.get r) ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.rip = expandPC base (if n.val % 4 = 0 then 0x46 else 0xf3) := by
  let chosen := step expandPrev s
  have prev := expand_prev_effect s live
  let tested := step expandTest chosen
  have alive : chosen.ms = none := (congrArg Cpu.ms prev).trans live
  have testedState := expansion_test_effect chosen alive
  have testedLive : tested.ms = none := (congrArg Cpu.ms testedState).trans alive
  have counter : chosen.regs.get .r12 = BitVec.ofNat 64 (n.val + 4) := by
    change (step expandPrev s).regs.get .r12 = _
    rw [prev, Regs.get_set_ne _ _ _ _ (by decide : GPR.r14 ≠ GPR.r12)]
    exact index
  have taken : Cc.ne.eval tested.flags = decide (n.val % 4 ≠ 0) := by
    change Cc.ne.eval (step expandTest chosen).flags = _
    rw [testedState, counter]
    exact expand_skip_condition n _ _
  have atTest : tested.rip = s.rip + 12#64 := by
    change (step expandTest (step expandPrev s)).rip = _
    rw [testedState, show chosen = _ from prev, BitVec.add_assoc]
    rfl
  have jump : tested.rip + 6#64 + 0xad#64 = expandPC base 0xf3 := by
    rw [atTest, pc, expandPC, expandPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have fall : tested.rip + 6#64 = expandPC base 0x46 := by
    rw [atTest, pc, expandPC, expandPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have regs : tested.regs = (s.regs.set .r14 (Value.trunc .d (s.mem.readSize .d (expandWordAddress s (-4#64))))) := by
    change (step expandTest (step expandPrev s)).regs = _
    rw [testedState, show chosen = _ from prev]
  have mem : tested.mem = s.mem := by change (step expandTest (step expandPrev s)).mem = _; rw [testedState, show chosen = _ from prev]
  have path : expandReadAndTest s = step ⟨.jcc .ne 0xad#64, 6⟩ tested := rfl
  dsimp only
  rw [path, step_jcc _ _ testedLive (fun _ => by rw [jump]; exact skip), taken]
  have previous : tested.regs.get .r14 = Value.trunc .d (s.mem.readSize .d (expandWordAddress s (-4#64))) := by
    rw [regs, Regs.get_set_same]
  have keep (r : GPR) (apart : r ≠ .r14) : tested.regs.get r = s.regs.get r := by
    rw [regs, Regs.get_set_ne _ _ _ _ apart.symm]
  by_cases rotate : n.val % 4 = 0
  · rw [show decide (n.val % 4 ≠ 0) = false by simp [rotate], if_pos rotate]
    exact ⟨previous, keep, mem, testedLive, fall⟩
  · rw [show decide (n.val % 4 ≠ 0) = true from decide_eq_true rotate, if_neg rotate]
    exact ⟨previous, keep, mem, testedLive, jump⟩

private theorem rotate_result (v : Val) (cf : Bool) :
    Value.writeView .d v (Flags.rotResult .ror .d (Value.trunc .d v) cf 8) =
      (((v.setWidth 32).rotateRight 8).setWidth 64) := by
  simp [Flags.rotResult, Size.bits, Value.trunc, Value.writeView, Size.mask, BitVec.rotateRight, BitVec.rotateRightAux]
  bv_kernel

theorem expand_rotate_effect (s : Cpu) (live : s.ms = none) :
    let out := step expandRotate s
    out.regs = s.regs.set .r14 (((s.regs.get .r14).setWidth 32).rotateRight 8 |>.setWidth 64) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 4#64 := by
  simp [expandRotate, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Flags.rotMasked, Flags.rotReduced, Size.bits, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg, rotate_result]

end Crypto.AES128CTR.X86_64
