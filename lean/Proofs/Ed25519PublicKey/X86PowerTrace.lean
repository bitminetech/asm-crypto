import Proofs.Ed25519PublicKey.X86PointSelectTrace
import Proofs.Ed25519PublicKey.X86PowerBranch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.X25519.Invert (exponent exponentWord)
open Crypto.X25519.Invert.X86_64 (countMove select_limb_effect shift_data test_data testLowBit skipZero)
open Crypto.X86_64.FieldReplay (fetch_loaded)

def powerLoadEvents (pc limb : Val) : List Event :=
  [(pc, powerProbeLoad[0]!, []), (pc + 3#64, powerProbeLoad[1]!, []),
    (pc + 7#64, powerProbeLoad[2]!, [⟨false, limb, 8⟩]),
    (pc + 12#64, powerProbeLoad[3]!, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerLoad_observed (s : Cpu) (i : Fin 255) (running : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    observeScalarCode powerProbeLoad s = powerLoadEvents s.rip (powerLimbAddress s i.val) := by
  let first := Crypto.Poly1305.X86_64.move .rax .r12
  let a := step first s
  let j := step powerLimbSelect a
  let loaded := step powerLimbLoad j
  have hA := move_effect s .rax .r12 running
  have liveA : a.ms = none := (congrArg Cpu.ms hA).trans running
  have aIndex : a.regs.get .rax = BitVec.ofNat 64 i.val := by
    change (step first s).regs.get .rax = _
    rw [hA, Regs.get_set_same, index]
  have aPtr : a.regs.get .r13 = s.regs.get .r13 := by
    change (step first s).regs.get .r13 = _
    rw [hA, Regs.get_set_ne _ _ _ _ (by decide)]
  have jPtr : j.regs.get .r13 = a.regs.get .r13 := by
    simp (config := {decide := true}) [j, powerLimbSelect, step, Cpu.stopped, liveA, Flags.shiftCount,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.trunc_q, Value.writeView_q, Regs.get_set_ne]
  obtain ⟨limb, pcJ, _, _, liveJ⟩ := select_limb_effect a liveA
  have jLimb : j.regs.get .rax = BitVec.ofNat 64 (i.val / 64) := by
    rw [show j.regs.get .rax = _ from limb, aIndex]
    apply BitVec.eq_of_toNat_eq
    have fit : i.val < 2^64 := by have := i.isLt; omega
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt (by omega : i.val / 64 < 2^64)]
  have jAddr : j.regs.get .r13 + j.regs.get .rax * 8#64 = powerLimbAddress s i.val := by
    rw [jPtr, aPtr, jLimb, ← show BitVec.ofNat 64 8 = 8#64 by rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
    rfl
  have aPC : a.rip = s.rip + 3#64 := congrArg Cpu.rip hA
  have jPC : j.rip = s.rip + 7#64 := by
    rw [show j.rip = _ from pcJ, aPC, BitVec.add_assoc]
    rfl
  have loadedPC : loaded.rip = s.rip + 12#64 := by
    rw [show loaded.rip = j.rip + 5#64 from congrArg Cpu.rip (powerLimbLoad_effect j liveJ),
      jPC, BitVec.add_assoc]
    rfl
  have read : localAccesses j powerLimbLoad = some [⟨false, powerLimbAddress s i.val, 8⟩] := by
    simp only [powerLimbLoad, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      powerLimbEA, Ea.addr, Ea.offset, Scale.toVal, Bool.false_eq_true, if_false, List.append_nil]
    change some [Crypto.ARM64.Imported.DataAccess.mk false (j.regs.get .r13 + j.regs.get .rax * 8#64 + 0#64) 8] = _
    rw [BitVec.add_zero, jAddr]
  change [(s.rip, first, (localAccesses s first).getD []),
      (a.rip, powerLimbSelect, (localAccesses a powerLimbSelect).getD []),
      (j.rip, powerLimbLoad, (localAccesses j powerLimbLoad).getD []),
      (loaded.rip, countMove, (localAccesses loaded countMove).getD [])] = _
  rw [aPC, jPC, loadedPC, read]
  rfl

set_option maxRecDepth 8192 in
theorem powerLoad_replaysPublic {windows base authority s} (i : Fin 255)
    (running : s.ms = none) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (place : PowerAccess (imageBase windows base .fieldPower) authority s powerProbeLoad) :
    LinkedReplay windows base authority s (powerLoadEvents s.rip (powerLimbAddress s i.val))
      (run powerProbeLoad s) := by
  rw [← powerLoad_observed s i running index]
  exact LinkedReplay.fromScalar (routine := .fieldPower) (fun _ => rfl) (scalarAccessTrace place)

def powerTailEvents (pc : Val) : List Event :=
  [(pc, powerShift, []), (pc + 3#64, testLowBit, []), (pc + 5#64, skipZero, [])]

theorem powerTail_replaysPublic {windows base authority s}
    (shift : PointControlAccess powerImage (imageBase windows base .fieldPower) authority s powerShift)
    (test : PowerAccess (imageBase windows base .fieldPower) authority (step powerShift s) powerProbeTest) :
    LinkedReplay windows base authority s (powerTailEvents s.rip)
      (run powerProbeTest (step powerShift s)) := by
  have first : LinkedReplay windows base authority s [(s.rip, powerShift, [])] (step powerShift s) := by
    obtain ⟨_, fits, site, instr⟩ := shift.site
    exact .step .fieldPower (fetch_loaded shift.code site fits instr) (.control shift.live shift.form)
      shift.grant (.nil _)
  have stage := shift_data s shift.live
  have shiftedPC : (step powerShift s).rip = s.rip + 3#64 := stage.2.1
  have testPC : (step testLowBit (step powerShift s)).rip = s.rip + 5#64 := by
    calc
      _ = (step powerShift s).rip + 2#64 := (test_data (step powerShift s) stage.2.2.1).2.1
      _ = _ := by rw [shiftedPC, BitVec.add_assoc]; rfl
  have second := LinkedReplay.fromScalar (routine := .fieldPower) (fun _ => rfl) (scalarAccessTrace test)
  have trace : observeScalarCode powerProbeTest (step powerShift s) =
      [(s.rip + 3#64, testLowBit, []), (s.rip + 5#64, skipZero, [])] := by
    change [((step powerShift s).rip, testLowBit, (localAccesses (step powerShift s) testLowBit).getD []),
      ((step testLowBit (step powerShift s)).rip, skipZero,
        (localAccesses (step testLowBit (step powerShift s)) skipZero).getD [])] = _
    rw [shiftedPC, testPC]
    rfl
  rw [trace] at second
  exact first.append second

attribute [local irreducible] powerSquared

set_option maxRecDepth 8192 in
theorem powerProbe_replaysPublic {windows base authority s} (i : Fin 255)
    (place : PowerRoundPlacement (imageBase windows base .fieldPower) authority s)
    (site : (powerSquared s).rip = imageBase windows base .fieldPower + 116#64)
    (running : (powerSquared s).ms = none)
    (index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (table : (powerSquared s).mem.readSize .q (powerLimbAddress (powerSquared s) i.val) = exponentWord (i.val / 64))
    (target : canonical (imageBase windows base .fieldPower + 156#64) = true) :
    LinkedReplay windows base authority (powerSquared s)
      (powerLoadEvents (powerSquared s).rip (powerLimbAddress (powerSquared s) i.val) ++
        powerTailEvents ((powerSquared s).rip + 15#64)) (powerProbed s) ∧
      (takesProduct (imageBase windows base .fieldPower) s ↔ exponent.testBit i.val = true) := by
  have load := powerLoad_replaysPublic i running index place.load
  have tail := powerTail_replaysPublic place.shift place.test
  have position := (powerProbeLoad_effect (powerSquared s) i running index).1
  rw [show (powerProbeLoaded s).rip = _ from position] at tail
  exact ⟨load.append tail, powerRound_takesProduct _ s i site running index table target⟩

end Crypto.Ed25519.PublicKey.X86_64
