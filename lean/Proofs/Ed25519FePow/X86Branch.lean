import Reference.Ed25519FePow
import Proofs.Ed25519PublicKey.X86PowerBranch

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.Ed25519.PublicKey.X86_64 (powerProbeLoad_effect powerLimbAddress powerSquared powerProbeLoaded
  powerProbed powerProbeTest powerProbeShifted powerShift)
open Crypto.X25519.Invert.X86_64 (shiftByCL shift_data testLowBit test_data skipZero)

theorem exponent_branch (s : Cpu) (i : Fin 255) (e : Nat) (live : s.ms = none)
    (counter : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (limb : s.regs.get .rax = exponentWord e (i.val / 64))
    (canonicalTarget : canonical (s.rip + 25#64) = true) :
    let out := step skipZero (step testLowBit (step shiftByCL s))
    out.rip = (if e.testBit i.val then s.rip + 7#64 else s.rip + 25#64) ∧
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
  have jump : tested.rip + 2#64 + 18#64 = s.rip + 25#64 := by
    change (step testLowBit shifted).rip + 2#64 + 18#64 = _
    rw [testPC, show shifted.rip = _ from shiftPC]
    simp only [BitVec.add_assoc]
    rfl
  change (step ⟨.jcc .e 18#64, 2⟩ tested).rip = _ ∧
    (step ⟨.jcc .e 18#64, 2⟩ tested).ms = _ ∧ (step ⟨.jcc .e 18#64, 2⟩ tested).mem = _
  rw [step_jcc _ _ testLive (by intro _; rwa [jump])]
  refine ⟨?_, testLive, testMemory.trans shiftMemory⟩
  change (if Cc.e.eval (step testLowBit shifted).flags then tested.rip + 2#64 + 18#64 else tested.rip + 2#64) = _
  rw [flag, bit, jump, show tested.rip = _ from testPC, show shifted.rip = _ from shiftPC]
  cases e.testBit i.val <;> simp [BitVec.add_assoc]

attribute [local irreducible] powerSquared run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem power_probe (base : Val) (s : Cpu) (i : Fin 255) (e : Nat)
    (pc : (powerSquared s).rip = base + 116#64)
    (live : (powerSquared s).ms = none)
    (index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (table : (powerSquared s).mem.readSize .q (powerLimbAddress (powerSquared s) i.val) = exponentWord e (i.val / 64))
    (target : canonical (base + 156#64) = true) :
    (powerProbed s).rip = base + (if e.testBit i.val then 138#64 else 156#64) ∧
      (powerProbed s).ms = none := by
  obtain ⟨next, counter, limb, running, _⟩ := powerProbeLoad_effect (powerSquared s) i live index
  have site : (powerProbeLoaded s).rip = base + 131#64 := by
    rw [show (powerProbeLoaded s).rip = _ from next, pc, BitVec.add_assoc]
    rfl
  have legal : canonical ((powerProbeLoaded s).rip + 25#64) = true := by
    rw [site, BitVec.add_assoc]
    exact target
  have branch := exponent_branch (powerProbeLoaded s) i e running counter (limb.trans table) legal
  have shape : powerProbed s = step skipZero (step testLowBit (step shiftByCL (powerProbeLoaded s))) := by
    unfold powerProbed powerProbeTest powerProbeShifted run
    rw [show powerShift = shiftByCL from rfl]
    rfl
  refine ⟨?_, ?_⟩
  · rw [shape, branch.1, site]
    cases e.testBit i.val <;> simp [BitVec.add_assoc]
  · exact shape.symm ▸ branch.2.1

end Crypto.Ed25519.FePow.X86_64
