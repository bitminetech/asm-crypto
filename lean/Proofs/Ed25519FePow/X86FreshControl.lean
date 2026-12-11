import Reference.Ed25519FePow
import Proofs.Ed25519FePow.X86Child
import Proofs.X25519Invert.X86ExponentTable

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.X25519.Invert.X86_64 (countMove count_effect shiftByCL shift_data testLowBit test_data decrement decrement_effect)

def powerLimbAddress (s : Cpu) (i : Nat) := s.regs.get .r13 + BitVec.ofNat 64 (8 * (i / 64))
def powerLimbSelect : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 6#8), 4⟩
def powerLimbEA : Ea := {base := some .r13, index := some .rax, scale := .s8}
def powerLimbLoad : Instr := ⟨.mov .q (.reg .rax) (.mem powerLimbEA), 5⟩

theorem powerLimbLoad_effect (s : Cpu) (live : s.ms = none) :
    step powerLimbLoad s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .r13 + s.regs.get .rax * 8#64))
      rip := s.rip + 5#64} := by
  rw [powerLimbLoad, step_mov_reg_mem _ _ _ live rfl]
  simp [Value.writeView_q, powerLimbEA, Ea.addr, Ea.offset, Scale.toVal]

set_option maxHeartbeats 3500000 in
theorem powerProbeLoad_effect (s : Cpu) (i : Fin 255) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    let out := execute powerProbeLoad s
    out.rip = s.rip + 15#64 ∧ out.regs.get .rcx = BitVec.ofNat 64 i.val ∧
      out.regs.get .rax = s.mem.readSize .q (powerLimbAddress s i.val) ∧
      out.ms = none ∧ out.mem = s.mem := by
  let a := step (Crypto.Poly1305.X86_64.move .rax .r12) s
  let j := step powerLimbSelect a
  let loaded := step powerLimbLoad j
  have hA := move_effect s .rax .r12 live
  have liveA : a.ms = none := (congrArg Cpu.ms hA).trans live
  have countA : a.regs.get .r12 = BitVec.ofNat 64 i.val := by
    change (step (Crypto.Poly1305.X86_64.move .rax .r12) s).regs.get .r12 = _
    rw [hA, Regs.get_set_ne _ _ _ _ (by decide), index]
  have keepA : a.regs.get .r13 = s.regs.get .r13 := by
    change (step (Crypto.Poly1305.X86_64.move .rax .r12) s).regs.get .r13 = _
    rw [hA, Regs.get_set_ne _ _ _ _ (by decide)]
  have keepJ : j.regs.get .r13 = a.regs.get .r13 := by
    simp (config := {decide := true}) [j, powerLimbSelect, step, Cpu.stopped, liveA, Flags.shiftCount,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.trunc_q, Value.writeView_q, Regs.get_set_ne]
  obtain ⟨limb, pcJ, countJ, memJ, liveJ⟩ := Crypto.X25519.Invert.X86_64.select_limb_effect a liveA
  have jLimb : j.regs.get .rax = BitVec.ofNat 64 (i.val / 64) := by
    have bitIndex : a.regs.get .rax = BitVec.ofNat 64 i.val := by
      change (step (Crypto.Poly1305.X86_64.move .rax .r12) s).regs.get .rax = _
      rw [hA, Regs.get_set_same, index]
    rw [show j.regs.get .rax = _ from limb, bitIndex]
    apply BitVec.eq_of_toNat_eq
    have fit : i.val < 2^64 := by have := i.isLt; omega
    have fitLimb : i.val / 64 < 2^64 := by omega
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt fitLimb]
  have jAddr : j.regs.get .r13 + j.regs.get .rax * 8#64 = powerLimbAddress s i.val := by
    rw [keepJ, keepA, jLimb, ← show BitVec.ofNat 64 8 = 8#64 by rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  have effect := powerLimbLoad_effect j liveJ
  have lCount : loaded.regs.get .r12 = BitVec.ofNat 64 i.val := by
    change (step powerLimbLoad j).regs.get .r12 = _
    rw [effect, Regs.get_set_ne _ _ _ _ (by decide)]
    exact countJ.trans countA
  have fits : Value.trunc .d (loaded.regs.get .r12) = loaded.regs.get .r12 := by
    rw [lCount]
    have checked : ∀ k : Fin 255, Value.trunc .d (BitVec.ofNat 64 k.val) = BitVec.ofNat 64 k.val := by decide +kernel
    exact checked i
  have lLive : loaded.ms = none := (congrArg Cpu.ms effect).trans liveJ
  change (step countMove loaded).rip = _ ∧ (step countMove loaded).regs.get .rcx = _ ∧
    (step countMove loaded).regs.get .rax = _ ∧ (step countMove loaded).ms = _ ∧ (step countMove loaded).mem = _
  rw [count_effect loaded lLive fits, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rax), lCount]
  have memoryA : a.mem = s.mem := by rw [show a = _ from hA]
  have memory : j.mem = s.mem := memJ.trans memoryA
  refine ⟨?_, rfl, ?_, lLive, (congrArg Cpu.mem effect).trans memory⟩
  · change (step powerLimbLoad j).rip + 3#64 = _
    rw [effect, show j.rip = _ from pcJ, show a.rip = _ from congrArg Cpu.rip hA]
    simp only [BitVec.add_assoc]
    rfl
  · change (step powerLimbLoad j).regs.get .rax = _
    rw [effect, Regs.get_set_same, jAddr, memory]

def powerSkip : Instr := ⟨.jcc .e 20#64, 2⟩

theorem exponent_branch (s : Cpu) (i : Fin 255) (e : Nat) (live : s.ms = none)
    (counter : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (limb : s.regs.get .rax = exponentWord e (i.val / 64))
    (canonicalTarget : canonical (s.rip + 27#64) = true) :
    let out := step powerSkip (step testLowBit (step shiftByCL s))
    out.rip = (if e.testBit i.val then s.rip + 7#64 else s.rip + 27#64) ∧
      out.ms = none ∧ out.mem = s.mem := by
  let shifted := step shiftByCL s
  let tested := step testLowBit shifted
  obtain ⟨word, shiftPC, shiftLive, shiftMemory⟩ := shift_data s live
  obtain ⟨flag, testPC, testLive, testMemory⟩ := test_data shifted shiftLive
  have bit : (shifted.regs.get .rax).getLsbD 0 = e.testBit i.val := by
    change ((step shiftByCL s).regs.get .rax).getLsbD 0 = _
    have count : (BitVec.ofNat 64 i.val).toNat = i.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    rw [word, counter, limb, count, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact exponentBit e i.val
  have jump : tested.rip + 2#64 + 20#64 = s.rip + 27#64 := by
    change (step testLowBit shifted).rip + 2#64 + 20#64 = _
    rw [testPC, show shifted.rip = _ from shiftPC]
    simp only [BitVec.add_assoc]
    rfl
  change (step ⟨.jcc .e 20#64, 2⟩ tested).rip = _ ∧
    (step ⟨.jcc .e 20#64, 2⟩ tested).ms = _ ∧ (step ⟨.jcc .e 20#64, 2⟩ tested).mem = _
  rw [step_jcc _ _ testLive (by intro _; rwa [jump])]
  refine ⟨?_, testLive, testMemory.trans shiftMemory⟩
  change (if Cc.e.eval (step testLowBit shifted).flags then tested.rip + 2#64 + 20#64 else tested.rip + 2#64) = _
  rw [flag, bit, jump, show tested.rip = _ from testPC, show shifted.rip = _ from shiftPC]
  cases e.testBit i.val <;> simp [BitVec.add_assoc]

def powerProbe (s : Cpu) := execute (powerProbeLoad ++ [powerShift] ++ powerProbeTest) s

theorem probe_effect (s : Cpu) (i : Fin 255) (e : Nat) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (table : s.mem.readSize .q (powerLimbAddress s i.val) = exponentWord e (i.val / 64))
    (target : canonical (s.rip + 42#64) = true) :
    (powerProbe s).rip = s.rip + (if e.testBit i.val then 22#64 else 42#64) ∧
      (powerProbe s).ms = none ∧ (powerProbe s).mem = s.mem := by
  let load := execute powerProbeLoad s
  obtain ⟨pc, cursor, word, awake, unchanged⟩ := powerProbeLoad_effect s i live index
  have targetOK : canonical (load.rip + 27#64) = true := by
    rw [show load.rip = _ from pc, BitVec.add_assoc]
    exact target
  have effect := exponent_branch load i e awake cursor (word.trans table) targetOK
  change (step powerSkip (step testLowBit (step shiftByCL load))).rip = _ ∧
    (step powerSkip (step testLowBit (step shiftByCL load))).ms = none ∧
    (step powerSkip (step testLowBit (step shiftByCL load))).mem = s.mem
  refine ⟨?_, effect.2.1, effect.2.2.trans unchanged⟩
  rw [effect.1, show load.rip = _ from pc]
  cases e.testBit i.val <;> simp [BitVec.add_assoc]

private theorem counter_flag (i : Fin 255) (flags : Flags) :
    Cc.ge.eval (Flags.sub .q (BitVec.ofNat 64 i.val) 1#64 flags) = decide (0 < i.val) := by
  have checked : ∀ j : Fin 255, Cc.ge.eval (Flags.sub .q (BitVec.ofNat 64 j.val) 1#64 default) =
      decide (0 < j.val) := by decide +kernel
  exact checked i

theorem latch_effect (s : Cpu) (i : Fin 255) (live : s.ms = none)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip - 102#64) = true) :
    let out := execute powerLatchCode s
    out.rip = (if 0 < i.val then s.rip - 102#64 else s.rip + 6#64) ∧
      out.regs = s.regs.set .r12 (s.regs.get .r12 - 1#64) ∧ out.mem = s.mem ∧ out.ms = none := by
  let next := step decrement s
  have effect := decrement_effect s live
  have nextPC : next.rip = s.rip + 4#64 := congrArg Cpu.rip effect
  have nextLive : next.ms = none := (congrArg Cpu.ms effect).trans live
  have nextReg : next.regs = s.regs.set .r12 (s.regs.get .r12 - 1#64) := congrArg Cpu.regs effect
  have nextMem : next.mem = s.mem := (congrArg Cpu.mem effect).trans rfl
  have branchPC : next.rip + 2#64 + (-108#64) = s.rip - 102#64 := by
    rw [nextPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have flag : Cc.ge.eval next.flags = decide (0 < i.val) := by
    change Cc.ge.eval (step decrement s).flags = _
    rw [effect]
    change Cc.ge.eval (Flags.sub .q (s.regs.get .r12) 1#64 s.flags) = _
    rw [count]
    exact counter_flag i s.flags
  change (step ⟨.jcc .ge (-108#64), 2⟩ next).rip = _ ∧
    (step ⟨.jcc .ge (-108#64), 2⟩ next).regs = _ ∧
    (step ⟨.jcc .ge (-108#64), 2⟩ next).mem = _ ∧
    (step ⟨.jcc .ge (-108#64), 2⟩ next).ms = _
  rw [step_jcc _ _ nextLive (by intro _; rw [branchPC]; exact target)]
  refine ⟨?_, nextReg, nextMem, nextLive⟩
  change (if Cc.ge.eval next.flags then next.rip + 2#64 + (-108#64) else next.rip + 2#64) = _
  rw [flag, branchPC, nextPC, BitVec.add_assoc]
  by_cases more : 0 < i.val <;> simp [more]

end Crypto.Ed25519.FePow.X86_64
