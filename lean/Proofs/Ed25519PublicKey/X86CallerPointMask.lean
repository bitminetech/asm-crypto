import Proofs.Ed25519PublicKey.X86CallerPointRoundDispatch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded decodeAt)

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
    rw [blockObservation_eq_scalar, maskLoad_observed s live] at access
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

private theorem maskControl_fromText {s : Cpu} {base : Val} {auth : Authority} {i : Instr}
    (off : Nat) (fit : off + i.len ≤ Crypto.Keccak256.byteLength pointMulImage)
    (small : off < 2^64) (origin : s.rip = base + BitVec.ofNat 64 off)
    (text : loaded pointMulImage base s) (code : CodeAuthority pointMulImage base auth)
    (image : decodeAt pointDecode pointMulImage off = some i)
    (live : s.ms = none) (kind : PointControlForm i) :
    PointControlAccess pointMulImage base auth s i := by
  refine ⟨⟨off, small, origin, image⟩, text, live, kind, ⟨?_, by simp⟩⟩
  rintro p ⟨j, inside, equal⟩
  subst p
  rw [origin, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact code.code _ (by change j < i.len at inside; omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem callerPointMask_fromMemory {base auth s}
    (code : CodeAuthority pointMulImage base auth) (text : loaded pointMulImage base s)
    (pc : s.rip = base + 398#64) (live : s.ms = none)
    (byte : canonical (scalarAddress s) = true ∧ auth.readable (scalarAddress s)) :
    MulMaskAccess base auth s := by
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
  have neg := maskNeg_effect bit bitLive
  have signLive : signed.ms = none := congrArg (fun v => v.2.2.2) neg
  have clear := maskClear_effect signed signLive
  have pcs := maskSuffix_pcs s live
  have loadPC : loadedState.rip = base + 416#64 := by rw [show loadedState.rip = _ from load.pc, pc, BitVec.add_assoc]; rfl
  have shiftPC : shifted.rip = base + 418#64 := by rw [show shifted.rip = _ from pcs.1, pc, BitVec.add_assoc]; rfl
  have bitPC : bit.rip = base + 421#64 := by rw [show bit.rip = _ from pcs.2.1, pc, BitVec.add_assoc]; rfl
  have signedPC : signed.rip = base + 424#64 := by rw [show signed.rip = _ from pcs.2.2, pc, BitVec.add_assoc]; rfl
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
  exact ⟨fragmentPlacement_fromText (off := 398) (by decide +kernel) pc text code
      (maskLoad_grants s auth live byte) load.live,
    maskControl_fromText 416 (by decide +kernel) (by decide) loadPC loadText code (by decide +kernel) load.live .maskShift,
    fragmentPlacement_fromText (off := 418) (by decide +kernel) shiftPC shiftText code
      (maskNoData shifted auth _ rfl) bitLive,
    maskControl_fromText 421 (by decide +kernel) (by decide) bitPC bitText code (by decide +kernel) bitLive .maskNegate,
    fragmentPlacement_fromText (off := 424) (by decide +kernel) signedPC signText code
      (maskNoData signed auth _ rfl) clearLive⟩

end Crypto.Ed25519.PublicKey.X86_64
