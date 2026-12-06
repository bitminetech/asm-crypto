import Proofs.Ed25519PublicKey.X86PowerExecution
import Proofs.X25519Invert.X86ExponentTable

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.X25519.Invert (exponent exponentWord)
open Crypto.X25519.Invert.X86_64 (countMove count_effect exponent_branch)
open Crypto.Poly1305.X86_64 (move_effect)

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
    let out := run powerProbeLoad s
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

attribute [local irreducible] powerSquared run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerRound_probeEffect (base : Val) (s : Cpu) (i : Fin 255)
    (pc : (powerSquared s).rip = base + 116#64)
    (live : (powerSquared s).ms = none)
    (index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (table : (powerSquared s).mem.readSize .q (powerLimbAddress (powerSquared s) i.val) = exponentWord (i.val / 64))
    (target : canonical (base + 156#64) = true) :
    (powerProbed s).rip = base + (if exponent.testBit i.val then 138#64 else 156#64) ∧
      (powerProbed s).ms = none := by
  obtain ⟨next, counter, limb, running, _⟩ := powerProbeLoad_effect (powerSquared s) i live index
  have site : (powerProbeLoaded s).rip = base + 131#64 := by
    rw [show (powerProbeLoaded s).rip = _ from next, pc, BitVec.add_assoc]
    rfl
  have legal : canonical ((powerProbeLoaded s).rip + 25#64) = true := by
    rw [site, BitVec.add_assoc]
    exact target
  have branch := exponent_branch (powerProbeLoaded s) i running counter (limb.trans table) legal
  have shape : powerProbed s = step Crypto.X25519.Invert.X86_64.skipZero
      (step Crypto.X25519.Invert.X86_64.testLowBit (step Crypto.X25519.Invert.X86_64.shiftByCL (powerProbeLoaded s))) := by
    unfold powerProbed powerProbeTest powerProbeShifted run
    rw [show powerShift = Crypto.X25519.Invert.X86_64.shiftByCL from rfl]
    rfl
  refine ⟨?_, ?_⟩
  · rw [shape, branch.1, site]
    cases exponent.testBit i.val <;> simp [BitVec.add_assoc]
  · exact shape.symm ▸ branch.2.1

theorem powerRound_takesProduct (base : Val) (s : Cpu) (i : Fin 255)
    (pc : (powerSquared s).rip = base + 116#64)
    (live : (powerSquared s).ms = none)
    (index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (table : (powerSquared s).mem.readSize .q (powerLimbAddress (powerSquared s) i.val) = exponentWord (i.val / 64))
    (target : canonical (base + 156#64) = true) :
    takesProduct base s ↔ exponent.testBit i.val = true := by
  change (powerProbed s).rip = base + 138#64 ↔ _
  rw [(powerRound_probeEffect base s i pc live index table target).1]
  cases exponent.testBit i.val <;> simp

end Crypto.Ed25519.PublicKey.X86_64
