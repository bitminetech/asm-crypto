import Proofs.Ed25519PointMul.X86Control
import Proofs.Ed25519PointMul.X86Mask

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64
  (checkedFragment fragmentPlacement_fromText fragmentDataGrants_fromObservations observedDataGrants)

def maskLoadEvents (pc src : Val) : List Event :=
  [(pc, maskMoveIndex, []), (pc + 3#64, maskShiftIndex, []),
    (pc + 6#64, maskReadByte, [⟨false, src, 1⟩]),
    (pc + 11#64, maskCountMove, []), (pc + 14#64, maskCountRestrict, [])]

private theorem countMovePC (s : Cpu) (live : s.ms = none) : (step maskCountMove s).rip = s.rip + 3#64 := by
  simp [maskCountMove, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, wellFormed2, Operand.isMem]

private theorem maskByte_observes (s : Cpu) :
    localAccesses s maskReadByte = some [⟨false, s.regs.get .rbp + s.regs.get .rax, 1⟩] := by
  simp [maskReadByte, maskByteEA, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.operandAccess, Crypto.X86_64.dataAccesses,
    Ea.addr, Ea.offset, Scale.toVal]

theorem maskLoad_observed (s : Cpu) (live : s.ms = none) :
    blockObservation mulMaskLoad s = maskLoadEvents s.rip (scalarAddress s) := by
  have copied : (step maskMoveIndex s).rip = s.rip + 3#64 := congrArg (fun v => v.2.1) (moveIndex_effect s live)
  have forIndex := maskedIndex_effect s live
  have atByte : (maskedIndex s).rip = s.rip + 6#64 := congrArg (fun v => v.2.1) forIndex
  have forByte := maskReadByte_effect (maskedIndex s) (congrArg (fun v => v.2.2.2) forIndex)
  have atCount : (maskedByte s).rip = s.rip + 11#64 := by
    rw [show (maskedByte s).rip = _ from congrArg (fun v => v.2.1) forByte, atByte, BitVec.add_assoc]
    rfl
  have afterCount : (copiedMaskCount s).rip = s.rip + 14#64 := by
    rw [show (copiedMaskCount s).rip = _ from countMovePC (maskedByte s) (congrArg (fun v => v.2.2.2) forByte),
      atCount, BitVec.add_assoc]
    rfl
  have address : (maskedIndex s).regs.get .rbp + (maskedIndex s).regs.get .rax = scalarAddress s := by
    rw [show (maskedIndex s).regs = _ from congrArg Prod.fst forIndex, Regs.get_set_same,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp)]
    rfl
  change [(s.rip, maskMoveIndex, []), ((step maskMoveIndex s).rip, maskShiftIndex, []),
    ((maskedIndex s).rip, maskReadByte, (localAccesses (maskedIndex s) maskReadByte).getD []),
    ((maskedByte s).rip, maskCountMove, []), ((copiedMaskCount s).rip, maskCountRestrict, [])] = _
  rw [copied, atByte, atCount, afterCount, maskByte_observes, address]
  rfl

private theorem maskInstruction_form (s : Cpu) {i : Instr} (inLoad : i ∈ mulMaskLoad) :
    (Crypto.BlsFpNeg.X86_64.localAccesses s i).isSome = true := by
  simp only [mulMaskLoad, List.mem_cons, List.mem_nil_iff, or_false] at inLoad
  rcases inLoad with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem maskLoad_grants (s : Cpu) (auth : Authority) (live : s.ms = none)
    (byte : canonical (scalarAddress s) = true ∧ auth.readable (scalarAddress s)) :
    observedDataGrants auth mulMaskLoad s := by
  apply fragmentDataGrants_fromObservations
  · intro i member u; exact maskInstruction_form u member
  · intro event seen a member p contains
    have access : a ∈ (blockObservation mulMaskLoad s).flatMap (fun e => e.2.2) :=
      List.mem_flatMap.mpr ⟨event, seen, member⟩
    rw [maskLoad_observed s live] at access
    have exactRead : a = ⟨false, scalarAddress s, 1⟩ := by
      simpa [maskLoadEvents] using access
    rw [exactRead] at contains
    obtain ⟨j, fit, addr⟩ := contains
    change j < 1 at fit
    have zero : j = 0 := by omega
    subst j
    subst p
    simpa [exactRead] using byte

private theorem maskNoData (s : Cpu) (auth : Authority) (i : Instr)
    (none : Crypto.BlsFpNeg.X86_64.localAccesses s i = some []) :
    observedDataGrants auth [i] s :=
  ⟨⟨[], none, by simp⟩, trivial⟩

def maskEvents (pc addr : Val) : List Event :=
  maskLoadEvents pc addr ++ [(pc + 17#64, mulScalarShift, []), (pc + 19#64, mulMaskAnd, []),
    (pc + 22#64, mulDecMask, []), (pc + 25#64, mulClearIndex, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem maskReplay {base auth s}
    (code : CodeAuthority pointMulImage base auth) (text : loaded pointMulImage base s)
    (pc : s.rip = base + 403#64) (live : s.ms = none)
    (byte : canonical (scalarAddress s) = true ∧ auth.readable (scalarAddress s)) :
    NativePath base auth s (maskEvents s.rip (scalarAddress s)) (mulMasked s) := by
  let loadedState := mulMaskLoaded s
  let shifted := mulMaskShifted s
  let bit := mulMaskBit s
  let signed := mulMaskSigned s
  have load := mulMaskLoaded_effect s live
  have small : (loadedState.regs.get .rcx).toNat < 8 := by
    rw [show loadedState.regs.get .rcx = _ from load.count]
    exact countFits (s.regs.get .r12)
  have fits : low32 (loadedState.regs.get .rdx) = loadedState.regs.get .rdx := by
    rw [show loadedState.regs.get .rdx = _ from load.byte]
    exact byteFits s (scalarAddress s)
  have shift := maskScalarShift_effect loadedState load.live small fits
  have shiftLive : shifted.ms = none := congrArg (fun v => v.2.2.2) shift
  have checkedBit := maskAnd_effect shifted shiftLive
  have bitLive : bit.ms = none := congrArg (fun v => v.2.2.2) checkedBit
  have neg := maskDec_effect bit bitLive
  have signLive : signed.ms = none := congrArg (fun v => v.2.2.2) neg
  have clear := maskClear_effect signed signLive
  have pcs := maskSuffix_pcs s live
  have loadPC : loadedState.rip = base + 420#64 := by rw [show loadedState.rip = _ from load.pc, pc, BitVec.add_assoc]; rfl
  have shiftPC : shifted.rip = base + 422#64 := by rw [show shifted.rip = _ from pcs.1, pc, BitVec.add_assoc]; rfl
  have bitPC : bit.rip = base + 425#64 := by rw [show bit.rip = _ from pcs.2.1, pc, BitVec.add_assoc]; rfl
  have signedPC : signed.rip = base + 428#64 := by rw [show signed.rip = _ from pcs.2.2, pc, BitVec.add_assoc]; rfl
  have loadText : loaded pointMulImage base loadedState := by unfold loaded at *; rw [load.memory]; exact text
  have shiftText : loaded pointMulImage base shifted := by
    unfold loaded at *
    rw [show shifted.mem = _ from congrArg (fun v => v.2.2.1) shift]
    exact loadText
  have bitText : loaded pointMulImage base bit := by
    unfold loaded at *
    rw [show bit.mem = _ from congrArg (fun v => v.2.2.1) checkedBit]
    exact shiftText
  have signText : loaded pointMulImage base signed := by
    unfold loaded at *
    rw [show signed.mem = _ from congrArg (fun v => v.2.2.1) neg]
    exact bitText
  have clearLive : (mulMasked s).ms = none := congrArg (fun v => v.2.2.2) clear
  have first := fragmentPlacement_fromText (decoder := pointDecode) (off := 403) (by decide +kernel) pc text code
      (maskLoad_grants s auth live byte) load.live
  obtain ⟨e0, run0, _, seen0⟩ := NativePath.ofSeedAccess first
  have run1 := replayControl (i := mulScalarShift) code loadText 420 (by decide +kernel) (by decide) loadPC load.live
    (by decide +kernel) .shift
  have second := fragmentPlacement_fromText (decoder := pointDecode) (off := 422) (by decide +kernel) shiftPC shiftText code
      (maskNoData shifted auth mulMaskAnd rfl) bitLive
  obtain ⟨e2, run2, _, seen2⟩ := NativePath.ofSeedAccess second
  have run3 := replayControl (i := mulDecMask) code bitText 425 (by decide +kernel) (by decide) bitPC bitLive
    (by decide +kernel) (.dec .q .rdx 3)
  have third := fragmentPlacement_fromText (decoder := pointDecode) (off := 428) (by decide +kernel) signedPC signText code
      (maskNoData signed auth mulClearIndex rfl) clearLive
  obtain ⟨e4, run4, _, seen4⟩ := NativePath.ofSeedAccess third
  have ob (u : Cpu) : blockObservation [mulMaskAnd] u = [(u.rip, mulMaskAnd, [])] := rfl
  have oc (u : Cpu) : blockObservation [mulClearIndex] u = [(u.rip, mulClearIndex, [])] := rfl
  rw [seen0, maskLoad_observed s live] at run0
  rw [show loadedState.rip = s.rip + 17#64 from load.pc] at run1
  rw [seen2, ob, show shifted.rip = _ from pcs.1] at run2
  rw [show bit.rip = _ from pcs.2.1] at run3
  rw [seen4, oc, show signed.rip = _ from pcs.2.2] at run4
  exact run0.append (run1.append (run2.append (run3.append run4)))

end Crypto.Ed25519.PointMul.X86_64
