import Proofs.Ed25519Verify.ARM64FlagReturn

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_word)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.BlsFp12Mul.ARM64 (view code_view)
open Crypto.Poly1305.ARM64 (fragment_replay NativeABIFields)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open private pair xorWord orWord setFlag zeroStatus from Proofs.Ed25519Verify.ARM64Compare
open private decodedPlatform from Proofs.Ed25519Sign.ARM64SavedArgs
open private replayLocal replayEvents from Proofs.Ed25519Verify.ARM64RootEntry
open private verifyText_size from Proofs.Ed25519Verify.ARM64Prelude

private def readPair (p : BitVec 64) : List DataAccess := [⟨false, p, 8⟩, ⟨false, p + 8#64, 8⟩]
private def step (pc sp : BitVec 64) (i : Nat) (observed : List DataAccess := []) : InstructionObservation :=
  ⟨pc + BitVec.ofNat 64 (4 * i), pc + BitVec.ofNat 64 (4 * i + 4), sp, sp, observed⟩

def compareTrace (pc sp sig flag : BitVec 64) : List InstructionObservation :=
  [step pc sp 0 (readPair sp), step pc sp 1 (readPair (sp + 16#64)),
   step pc sp 2 (readPair sig), step pc sp 3 (readPair (sig + 16#64)),
   step pc sp 4, step pc sp 5, step pc sp 6, step pc sp 7, step pc sp 8, step pc sp 9,
   step pc sp 10, step pc sp 11, step pc sp 12, step pc sp 13 [⟨true, flag, 8⟩],
   step pc sp 14, ⟨pc + 60#64, pc + 72#64, sp, sp, []⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem compare_events (s : State) (q : CompareAccess s) :
    decodedEvents compareCode s ++ [instructionObservation (.b 12) (runDecoded compareCode s)] =
      compareTrace s.pc s.sp (s.readReg64 .x21) (s.readReg64 .x22) := by
  have r0 := q.encoded 0
  have r1 := q.encoded 1
  have r2 := q.encoded 2
  have r3 := q.encoded 3
  have k0 := q.signature 0
  have k1 := q.signature 1
  have k2 := q.signature 2
  have k3 := q.signature 3
  have w := q.flag
  have alignment := q.aligned
  unfold State.spAligned at alignment
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read, BitVec.add_assoc]
    at r0 r1 r2 r3 k0 k1 k2 k3 w
  simp (config := {decide := true}) [compareCode, pair, xorWord, orWord, setFlag, zeroStatus,
    compareTrace, step, readPair, decodedEvents, instructionObservation, dataAccesses, runDecoded,
    execInstWithSvc, execLdp, execLogicalShift, execAddSubImm, execCondSelect, execStr, execMoveWide,
    evalLogical, shiftVal, shift64, evalAddSub, ConditionHolds, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    RegFile.read, RegFile.write, State.setPState, State.advancePC, State.setPC, State.setMem,
    Memory.readSized, Memory.writeSized, State.spAligned, r0, r1, r2, r3, k0, k1, k2, k3, w,
    alignment, BitVec.add_assoc]

private def compareScope (base : BitVec 64) (root : State) (sp : BitVec 64) : BorrowScope :=
  ⟨fun p => (verifyText base).Contains p ∨ (⟨root.readReg64 .x2, 32⟩ : Region).Contains p ∨
      (⟨sp, 32⟩ : Region).Contains p, (flagArea root).Contains⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem comparison_scheduled {base scope root s text}
    (q : PreludeInput base scope root text) (cur : RootCursor base scope root s 312)
    (r : RootRead scope root ⟨root.readReg64 .x2, 32⟩)
    (flag : RootWrite scope root (flagArea root)) (separate : (flagArea root).Disjoint text)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ out, Schedule env tick ⟨s, fpcr⟩ (compareTrace (base + 312#64) s.sp
      (root.readReg64 .x2) (root.readReg64 .x3)) ⟨out, fpcr⟩ ∧
      WrittenFlag base scope root out (if fieldAt s s.sp = fieldAt root (root.readReg64 .x2) then 1#64 else 0#64) := by
  let child := compareScope base root s.sp
  let clipped := view child s
  let compared := runDecoded compareCode clipped
  have regFlag : clipped.readReg64 .x22 = root.readReg64 .x3 := cur.registers.2.2.2
  have regSig : clipped.readReg64 .x21 = root.readReg64 .x2 := cur.registers.2.2.1
  have slotEq : Crypto.HMACSHA256.regionSlice (localFrame root.sp) 1216 32 = (⟨s.sp, 32⟩ : Region) := by
    simpa [slot] using rootSlice cur.sp 0 32
  have saved := cur.stack.slice 1216 32 (by decide)
  have stackValid : (⟨s.sp, 32⟩ : Region).Valid := slotEq ▸ saved.1
  have stackRead : ∀ p, (⟨s.sp, 32⟩ : Region).Contains p → s.mem.canRead p 1 = true := slotEq ▸ saved.2.2.1
  have grants : CompareAccess clipped := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (s.sp &&& 15#64 == 0#64) = true
      rw [cur.sp]
      exact beq_iff_eq.mpr (Crypto.Ed25519.PublicKey.ARM64.subAligned root.sp 704
        (by have := cur.stack.space; omega) (by decide) cur.stack.aligned)
    · intro i
      exact view_region_read (scope := child) (s := s) (r := ⟨s.sp, 32⟩) stackValid
        (fun _ hit => .inl (.inr (.inr hit))) stackRead _ _
        (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
    · intro i
      rw [regSig]
      exact view_region_read (scope := child) (s := s) (r := ⟨root.readReg64 .x2, 32⟩) r.valid
        (fun _ hit => .inl (.inr (.inl hit))) (r.current cur) _ _
        (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
    · rw [regFlag]
      have own := view_region_write (scope := child) (s := s) flag.valid (fun _ h => h)
        (flag.current cur) 0 8 (by change 0 + 8 ≤ 8; decide)
      simpa [flagArea] using own
  have code : (program base).CodeLoaded clipped.mem := by
    apply code_view (cur.code q)
    intro i fits
    rw [verifyText_size] at fits
    exact .inl (.inl (caller_region_contains_offset _ q.verifyTextValid i fits))
  have effect := compare_effect clipped grants
  have running : compared.status = .Running := effect.status.trans cur.live
  obtain ⟨ev, replay⟩ := fragment_replay (s := clipped) compare_decodes.1 cur.pc code running
  have path : LinkedExecution (rootImage base) clipped ev compared := replayLocal replay (by decide +kernel)
  have comparedPC : compared.pc = base + 372#64 := by
    rw [effect.pc, show clipped.pc = s.pc from rfl, cur.pc, BitVec.add_assoc]
    rfl
  have tail := oneStep (off := 372) (op := .b 12) (by decide) compare_decodes.2.1
    comparedPC running running (path.keeps_code code) (.pure (operation_jump 12))
  have obs := compare_events clipped grants
  have shape : ev ++ [instructionObservation (.b 12) compared] =
      compareTrace (base + 312#64) s.sp (root.readReg64 .x2) (root.readReg64 .x3) := by
    rw [replayEvents replay]
    rw [obs, show clipped.pc = s.pc from rfl, cur.pc, regSig, regFlag]
    rfl
  have included (p : Address) : child.protected p → scope.protected p := by
    rintro ((codeHit | sigHit | stackHit) | flagHit)
    · exact q.textOwned p (q.verifyTextContains p codeHit)
    · exact r.owns p sigHit
    · exact .inr (q.privateStack p (saved.2.1 p (slotEq ▸ stackHit)))
    · exact .inr (flag.owns p flagHit)
  have result := path.append tail
  let final := execute (.b 12) compared
  have returnPC : final.pc = base + 384#64 := by
    change compared.pc + 12#64 = _
    rw [comparedPC, BitVec.add_assoc]
    rfl
  have registerResult : final.readReg64 .x0 = 0 := effect.code
  have platform : NativeABIFields s final := by
    have same : NativeABIFields s clipped := ⟨rfl, rfl, rfl, rfl⟩
    have jump : NativeABIFields compared final := ⟨rfl, rfl, rfl, rfl⟩
    exact Crypto.Ed25519.PointEncode.ARM64.platformCompose same
      (Crypto.Ed25519.PointEncode.ARM64.platformCompose
        (decodedPlatform compareCode clipped (by decide +kernel)) jump)
  have stored : final.mem.read64 (root.readReg64 .x3) =
      if fieldAt s s.sp = fieldAt root (root.readReg64 .x2) then 1#64 else 0#64 := by
    change compared.mem.read64 (root.readReg64 .x3) = _
    rw [effect.mem, regFlag, regSig, show clipped.sp = s.sp from rfl, view_field, view_field, r.field cur]
    let value : BitVec 64 := if fieldAt s s.sp = fieldAt root (root.readReg64 .x2) then 1 else 0
    have write := writeWords_word clipped.mem (root.readReg64 .x3) (fun _ => value) 1 0 (by decide) (by decide)
    simpa [Crypto.HMACSHA256.ARM64.writeWords, value] using write
  exact flag_stage q cur flag separate (shape ▸ result) included (fun _ h => h) returnPC effect.sp
    running registerResult platform stored env tick fpcr

theorem comparison_pair {base scopeL scopeR s t u v text}
    (q : PreludeInput base scopeL s text) (r : PreludeInput base scopeR t text)
    (a : RootCursor base scopeL s u 312) (b : RootCursor base scopeR t v 312)
    (sameSP : s.sp = t.sp) (sameSig : s.readReg64 .x2 = t.readReg64 .x2)
    (sameFlag : s.readReg64 .x3 = t.readReg64 .x3) (sameReturn : s.readReg64 .lr = t.readReg64 .lr)
    (sigL : RootRead scopeL s ⟨s.readReg64 .x2, 32⟩)
    (sigR : RootRead scopeR t ⟨t.readReg64 .x2, 32⟩)
    (flagL : RootWrite scopeL s (flagArea s)) (flagR : RootWrite scopeR t (flagArea t))
    (apartL : (flagArea s).Disjoint text) (apartR : (flagArea t).Disjoint text)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ outL outR ev, Schedule envL tickL ⟨u, fpcrL⟩ ev ⟨outL, fpcrL⟩ ∧
      Schedule envR tickR ⟨v, fpcrR⟩ ev ⟨outR, fpcrR⟩ ∧
      Returned s outL 0 ∧ Returned t outR 0 ∧
      outL.mem.read64 (s.readReg64 .x3) = (if fieldAt u u.sp = fieldAt s (s.readReg64 .x2) then 1#64 else 0#64) ∧
      outR.mem.read64 (t.readReg64 .x3) = (if fieldAt v v.sp = fieldAt t (t.readReg64 .x2) then 1#64 else 0#64) ∧
      (∀ p, scopeL.protected p → ¬(localFrame s.sp).Contains p → ¬(flagArea s).Contains p →
        outL.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(localFrame t.sp).Contains p → ¬(flagArea t).Contains p →
        outR.mem.cells p = t.mem.cells p) ∧ ev.length ≤ 24 := by
  obtain ⟨c, left, doneL⟩ := comparison_scheduled q a sigL flagL apartL envL tickL fpcrL
  obtain ⟨d, right, doneR⟩ := comparison_scheduled r b sigR flagR apartR envR tickR fpcrR
  have bodySP : u.sp = v.sp := a.sp.trans ((congrArg (· - 704#64) sameSP).trans b.sp.symm)
  rw [← bodySP, ← sameSig, ← sameFlag] at right
  let front := compareTrace (base + 312#64) u.sp (s.readReg64 .x2) (s.readReg64 .x3)
  obtain ⟨outL, topL, retL, resultL, frameL⟩ := doneL.complete flagL envL (tickL + front.length) fpcrL
  obtain ⟨outR, topR, retR, resultR, frameR⟩ := doneR.complete flagR envR (tickR + front.length) fpcrR
  have leavePC : c.pc = d.pc := doneL.leave.pc.trans doneR.leave.pc.symm
  have leaveSP : c.sp = d.sp :=
    doneL.leave.saved.stack.trans ((congrArg (· - 704#64) sameSP).trans doneR.leave.saved.stack.symm)
  rw [← leavePC, ← leaveSP, ← sameReturn] at topR
  exact ⟨outL, outR, _, left.append topL, right.append topR, retL, retR, resultL, resultR, frameL, frameR,
    by simp [compareTrace, front, restoreTrace]⟩

end Crypto.Ed25519.Verify.ARM64
