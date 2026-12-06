import Proofs.Ed25519PublicKey.X86CallerPointOutput
import Proofs.Ed25519PublicKey.X86PowerTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Invert (exponent exponentWord)
open Crypto.X25519.Invert.X86_64 (shift_data)

private theorem powerRead_grants (s : Cpu) (auth : Authority) (i : Fin 255) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (read : FieldReadBytes auth (s.regs.get .r13) 32) :
    observedDataGrants auth powerProbeLoad s := by
  apply fragmentDataGrants_fromObservations
  · intro instr member u
    simp only [powerProbeLoad, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl
  · intro event seen a member p region
    have hit : a ∈ (blockObservation powerProbeLoad s).flatMap (fun e => e.2.2) :=
      List.mem_flatMap.mpr ⟨event, seen, member⟩
    rw [blockObservation_eq_scalar, powerLoad_observed s i live index] at hit
    have exactRead : a = ⟨false, powerLimbAddress s i.val, 8⟩ := by simpa [powerLoadEvents] using hit
    rw [exactRead] at region
    obtain ⟨j, fit, address⟩ := region
    change j < 8 at fit
    subst p
    rw [exactRead]
    unfold powerLimbAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read (8 * (i.val / 64) + j) (by have := i.isLt; omega)

structure CallerPowerProbe (base : Val) (auth : Authority) (s : Cpu) (i : Fin 255) : Prop where
  load : PowerAccess base auth (powerSquared s) powerProbeLoad
  shift : PointControlAccess powerImage base auth (powerProbeLoaded s) powerShift
  test : PowerAccess base auth (powerProbeShifted s) powerProbeTest
  path : PowerPath base auth (powerSquared s) (powerProbed s)
  pc : (powerProbed s).rip = base + (if exponent.testBit i.val then 138#64 else 156#64)
  live : (powerProbed s).ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem callerPowerProbe_fromMemory {base auth s} (i : Fin 255)
    (text : loaded powerImage base (powerSquared s)) (code : CodeAuthority powerImage base auth)
    (pc : (powerSquared s).rip = base + 116#64) (live : (powerSquared s).ms = none)
    (index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (read : FieldReadBytes auth ((powerSquared s).regs.get .r13) 32)
    (table : (powerSquared s).mem.readSize .q (powerLimbAddress (powerSquared s) i.val) = exponentWord (i.val / 64)) :
    CallerPowerProbe base auth s i := by
  let start := powerSquared s
  let loadedState := powerProbeLoaded s
  let shifted := powerProbeShifted s
  have loadedView := powerProbeLoad_effect start i live index
  have actual := shift_data loadedState loadedView.2.2.2.1
  have realShift : step Crypto.X25519.Invert.X86_64.shiftByCL loadedState = shifted := rfl
  have afterShift : shifted.ms = none := realShift ▸ actual.2.2.1
  have canonicalTarget : canonical (base + 156#64) = true := (code.code 156 (by decide +kernel)).1
  have endView := powerRound_probeEffect base s i pc live index table canonicalTarget
  have atLoad : loadedState.rip = base + 131#64 := by rw [show loadedState.rip = _ from loadedView.1, pc, BitVec.add_assoc]; rfl
  have atShift : shifted.rip = base + 134#64 := by
    rw [← realShift, actual.2.1, atLoad, BitVec.add_assoc]
    rfl
  have loadPlace : PowerAccess base auth start powerProbeLoad :=
    fragmentPlacement_fromText (off := 116) (by decide +kernel) pc text code
      (powerRead_grants start auth i live index read) loadedView.2.2.2.1
  have loadedBytes := fragment_keepsText loadPlace code text
  have shiftedBytes : loaded powerImage base shifted := by
    unfold loaded at *
    rw [← realShift, actual.2.2.2]
    exact loadedBytes
  have shiftPlace : PointControlAccess powerImage base auth loadedState powerShift := by
    refine ⟨⟨131, by decide, atLoad, by decide +kernel⟩, loadedBytes, loadedView.2.2.2.1, .exponentShift, ⟨?_, by simp⟩⟩
    rintro p ⟨j, fit, eq⟩
    change j < 3 at fit
    subst p
    rw [atLoad, BitVec.add_assoc, ← BitVec.ofNat_add]
    have enough : 134 < Crypto.Keccak256.byteLength powerImage := by decide +kernel
    exact code.code _ (by omega)
  have testPlace : PowerAccess base auth shifted powerProbeTest :=
    fragmentPlacement_fromText (off := 134) (by decide +kernel) atShift shiftedBytes code
      (by exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩) endView.2
  exact ⟨loadPlace, shiftPlace, testPlace, .trans (.fragment (MachineSeedPath.fragment loadPlace))
    (.trans (.fromControl shiftPlace) (.fragment (MachineSeedPath.fragment testPlace))), endView.1, endView.2⟩


open Crypto.X25519.Invert.X86_64 (countMove count_effect select_limb_effect shiftByCL testLowBit test_data)
open Crypto.Poly1305.X86_64 (move move_effect)

private theorem exponentImmediate_keeps (s : Cpu) (live : s.ms = none) (r : GPR) (held : r ≠ .rax) :
    (step powerLimbSelect s).regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [powerLimbSelect, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc_q, Value.writeView_q, Regs.get_set_ne, Ne.symm held]

private theorem exponentCL_keeps (s : Cpu) (live : s.ms = none) (r : GPR) (held : r ≠ .rax) :
    (step shiftByCL s).regs.get r = s.regs.get r := by
  by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
    simp (config := {decide := true}) [shiftByCL, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.trunc_q,
      Value.writeView_q, Regs.get_set_ne, Ne.symm held, zero]

private theorem exponentTest_keeps (s : Cpu) (live : s.ms = none) :
    (step testLowBit s).regs = s.regs := by
  simp [testLowBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

private theorem exponentBranch_keeps (s : Cpu) (live : s.ms = none) :
    (step ⟨.jcc .e 18#64, 2⟩ s).regs = s.regs := by
  by_cases taken : Cc.e.eval s.flags = true <;> by_cases target : canonical (s.rip + 2#64 + 18#64) = true <;>
    simp [step, Op.lockIllegal, Cpu.stopped, live, Cpu.setRipChecked, Cpu.halt, Cpu.setRip, taken, target]

set_option maxRecDepth 8192 in
theorem powerProbeLoad_keeps (s : Cpu) (i : Fin 255) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (r : GPR) (ax : r ≠ .rax) (cx : r ≠ .rcx) :
    (run powerProbeLoad s).regs.get r = s.regs.get r := by
  let moved := step (move .rax .r12) s
  let chosen := step powerLimbSelect moved
  let loadedState := step powerLimbLoad chosen
  have move := move_effect s .rax .r12 live
  have moveLive : moved.ms = none := (congrArg Cpu.ms move).trans live
  have choose := select_limb_effect moved moveLive
  have chosenLive : chosen.ms = none := choose.2.2.2.2
  have fetch := powerLimbLoad_effect chosen chosenLive
  have fetchedLive : loadedState.ms = none := (congrArg Cpu.ms fetch).trans chosenLive
  have indexWord : loadedState.regs.get .r12 = BitVec.ofNat 64 i.val := by
    rw [show loadedState = _ from fetch, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12)]
    have remains := choose.2.2.1
    change chosen.regs.get .r12 = BitVec.ofNat 64 i.val
    rw [show chosen.regs.get .r12 = _ from remains, show moved = _ from move,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r12), index]
  have fits : Value.trunc .d (loadedState.regs.get .r12) = loadedState.regs.get .r12 := by
    rw [indexWord]
    exact (show ∀ i : Fin 255, Value.trunc .d (BitVec.ofNat 64 i.val) = BitVec.ofNat 64 i.val by decide +kernel) i
  change (step countMove loadedState).regs.get r = _
  rw [count_effect loadedState fetchedLive fits, Regs.get_set_ne _ _ _ _ (Ne.symm cx)]
  change loadedState.regs.get r = _
  rw [show loadedState = _ from fetch, Regs.get_set_ne _ _ _ _ (Ne.symm ax)]
  have keepLimb : chosen.regs.get r = moved.regs.get r := exponentImmediate_keeps moved moveLive r ax
  rw [keepLimb, show moved = _ from move, Regs.get_set_ne _ _ _ _ (Ne.symm ax)]

set_option maxRecDepth 8192 in
theorem callerPowerProbe_keeps (s : Cpu) (i : Fin 255) (live : (powerSquared s).ms = none)
    (index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (r : GPR) (ax : r ≠ .rax) (cx : r ≠ .rcx) :
    (powerProbed s).regs.get r = (powerSquared s).regs.get r := by
  let pre := powerProbeLoaded s
  let shifted := powerProbeShifted s
  let tested := step testLowBit shifted
  have before := powerProbeLoad_effect (powerSquared s) i live index
  have l := before.2.2.2.1
  have shift := shift_data pre l
  have sLive : shifted.ms = none := shift.2.2.1
  have tLive : tested.ms = none := (test_data shifted sLive).2.2.1
  change (step ⟨.jcc .e 18#64, 2⟩ tested).regs.get r = _
  rw [exponentBranch_keeps _ tLive]
  change (step testLowBit shifted).regs.get r = _
  rw [exponentTest_keeps _ sLive]
  change (step shiftByCL pre).regs.get r = _
  have kept : (step shiftByCL pre).regs.get r = pre.regs.get r := exponentCL_keeps pre l r ax
  exact kept.trans (powerProbeLoad_keeps (powerSquared s) i live index r ax cx)

end Crypto.Ed25519.PublicKey.X86_64
