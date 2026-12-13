import Proofs.Ed25519Verify.ARM64DecodeAdmission
import Proofs.Ed25519Sign.ARM64ScheduleGrants
import Proofs.Ed25519Sign.ARM64SavedArgs
import Proofs.Ed25519Sign.ARM64ExpandPlatform

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported hiding callerOutput
open Crypto.HMACSHA256 (stackRegion_valid stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside savedRegister)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointDecode.ARM64 hiding program savedArea
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open private decodedPlatform from Proofs.Ed25519Sign.ARM64SavedArgs

def verifyText (base : BitVec 64) : Region := ⟨base, entryExtent⟩

set_option maxRecDepth 20000 in
private theorem verifyText_size_zero : (program 0#64).code.length = entryExtent := by decide +kernel

private theorem verifyText_size (base : BitVec 64) : (program base).code.length = entryExtent :=
  verifyText_size_zero

structure PreludeInput (base : BitVec 64) (scope : BorrowScope) (s : State) (text : Region) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  code : (program base).CodeLoaded s.mem
  verifyTextValid : (verifyText base).Valid
  verifyTextContains : ∀ p, (verifyText base).Contains p → text.Contains p
  privateStack : ∀ p, (localFrame s.sp).Contains p → scope.exclusive p
  stack : Stack s.sp s.mem
  textOwned : ∀ p, text.Contains p → scope.protected p
  textApart : (localFrame s.sp).Disjoint text
  decoder : DecoderImages (base + 0xde0#64) s.mem text
  baseAlign : base.toNat % 8 = 0
  keyValid : (inputArea s).Valid
  keyApart : (localFrame s.sp).Disjoint (inputArea s)
  keyOwned : ∀ p, (inputArea s).Contains p → scope.protected p
  keyRead : ∀ p, (inputArea s).Contains p → s.mem.canRead p 1 = true

private theorem frameKeeps {s : State} (stack : Stack s.sp s.mem) (p : BitVec 64)
    (outside : ¬(savedArea s.sp).Contains p) : (frameMem s 96#64).cells p = s.mem.cells p := by
  have frame := stackRegion_valid s.sp 1920 stack.space
  have tail : savedArea s.sp = (⟨s.sp - 96#64, 96⟩ : Region) :=
    stackRegion_slice s.sp 1920 1824 96 (by decide)
  have valid : (⟨s.sp - 96#64, 96⟩ : Region).Valid :=
    tail ▸ regionSlice_valid (localFrame s.sp) 1824 96 frame (by change 1824 + 96 ≤ 1920; decide)
  apply writeWords_outside
  exact caller_outside_delta _ valid p (fun hit => outside (tail.symm ▸ hit))

theorem Schedule_keepsVerifierStack {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before after events} (run : Schedule env tick before events after) {root : BitVec 64}
    (privateStack : ∀ p, (localFrame root).Contains p → scope.exclusive p)
    (stack : Stack root before.cpu.mem) : Stack root after.cpu.mem := by
  have own (p : BitVec 64) (hit : (localFrame root).Contains p) : scope.protected p :=
    Or.inr (privateStack p hit)
  exact ⟨stack.space, stack.aligned, fun p hit => (run.keepsGrants p (own p hit)).2 (stack.readable p hit),
    fun p hit => (run.keepsWrite p (own p hit)).trans (stack.writable p hit)⟩

structure PreparedDecode {base : BitVec 64} {scope : BorrowScope} {s : State} {text : Region}
    (q : PreludeInput base scope s text) (entry : State) : Prop where
  start : entry.pc = base + 0xde0#64
  returnTo : entry.readReg64 .lr = base + 60#64
  running : entry.status = .Running
  depth : entry.sp = s.sp - 704#64
  key : entry.readReg64 .x0 = s.readReg64 .x0
  resultSlot : entry.readReg64 .x1 = entry.sp
  registers : entry.readReg64 .x19 = s.readReg64 .x0 ∧
    entry.readReg64 .x20 = s.readReg64 .x1 ∧ entry.readReg64 .x21 = s.readReg64 .x2 ∧
    entry.readReg64 .x22 = s.readReg64 .x3
  platform : NativeABIFields s entry
  stack : Stack s.sp entry.mem
  cells : ∀ p, scope.protected p → ¬(savedArea s.sp).Contains p → entry.mem.cells p = s.mem.cells p
  saves : ∀ i : Fin 12, entry.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (savedRegister i.val)
  raw : rawEncoding entry = rawEncoding s
  geometry : CallerGeometry (base + 0xde0#64) entry
  owned : Ownership (base + 0xde0#64) scope entry

private theorem dispatchDecoder (s : State) : childEntry .decode s = decoderEntry s := rfl

private theorem decoderNativeArgs (s : State) :
    let t := childEntry .decode s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.sp ∧
      t.readReg64 .x19 = s.readReg64 .x0 ∧ t.readReg64 .x20 = s.readReg64 .x1 ∧
      t.readReg64 .x21 = s.readReg64 .x2 ∧ t.readReg64 .x22 = s.readReg64 .x3 :=
  (decoder_setup s).2.2.2.2

private theorem decoderPlatform (s : State) : NativeABIFields s (childEntry .decode s) :=
  decodedPlatform (decoderSetup ++ [decoderBranch]) s (by decide +kernel)

private theorem PreludeInput.rootOwns {base : BitVec 64} {scope : BorrowScope} {s : State} {text : Region}
    (q : PreludeInput base scope s text) (i : Nat) (fit : i < entryExtent) :
    scope.protected (base + BitVec.ofNat 64 i) :=
  q.textOwned _ (q.verifyTextContains _ (caller_region_contains_offset _ q.verifyTextValid i fit))

private structure AfterSave (base : BitVec 64) (scope : BorrowScope) (initial state : State) : Prop where
  pc : state.pc = base + 32#64
  live : state.status = .Running
  sp : state.sp = initial.sp - 704#64
  code : (program base).CodeLoaded state.mem
  args : ∀ r, r ≠ .sp → r ≠ .fp → state.readReg64 r = initial.readReg64 r
  platform : NativeABIFields initial state
  survives : ∀ p, scope.protected p → ¬(savedArea initial.sp).Contains p →
    state.mem.cells p = initial.mem.cells p
  saves : ∀ i : Fin 12, state.mem.read64 (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    initial.readReg64 (savedRegister i.val)

private theorem verifierEntryPlatform (s : State) : NativeABIFields s (entered s) :=
  decodedPlatform save s (by decide +kernel)

private theorem AfterSave.codePreserved {base : BitVec 64} {scope : BorrowScope} {s out : State} {text : Region}
    (q : PreludeInput base scope s text)
    (survives : ∀ p, scope.protected p → ¬(savedArea s.sp).Contains p → out.mem.cells p = s.mem.cells p) :
    (program base).CodeLoaded out.mem := by
  have outsideStack (p : BitVec 64) (outside : ¬(localFrame s.sp).Contains p) :
      ¬(savedArea s.sp).Contains p := fun hit => outside ((q.stack.slice 1824 96 (by decide)).2.1 p hit)
  apply codeLoaded_of_cells q.code
  intro i fits
  rw [verifyText_size] at fits
  have contains := q.verifyTextContains _ (caller_region_contains_offset _ q.verifyTextValid i fits)
  exact survives _ (q.rootOwns i fits) (outsideStack _ (fun hit => q.textApart _ ⟨hit, contains⟩))

attribute [local irreducible] entered in
set_option maxRecDepth 20000 in
private theorem saveAbi {base : BitVec 64} {scope : BorrowScope} {s afterSave : State} {text : Region}
    (q : PreludeInput base scope s text) (cpuSave : CPUProjection afterSave = CPUProjection (entered s)) :
    afterSave.pc = base + 32#64 ∧ afterSave.status = .Running ∧ afterSave.sp = s.sp - 704#64 ∧
      (∀ r, r ≠ .sp → r ≠ .fp → afterSave.readReg64 r = s.readReg64 r) := by
  obtain ⟨sp, pc, status, _, regs⟩ := entered_effect s q.stack
  have projectedPC : afterSave.pc = (entered s).pc :=
    (projection_pc afterSave).symm.trans
      ((congrArg State.pc cpuSave).trans (projection_pc (entered s)))
  have projectedSP : afterSave.sp = (entered s).sp :=
    (projection_sp afterSave).symm.trans
      ((congrArg State.sp cpuSave).trans (projection_sp (entered s)))
  have projectedStatus : afterSave.status = (entered s).status :=
    (projection_status afterSave).symm.trans
      ((congrArg State.status cpuSave).trans (projection_status (entered s)))
  refine ⟨projectedPC.trans (pc.trans (congrArg (· + 32#64) q.pc)), projectedStatus.trans (status.trans q.live),
    projectedSP.trans sp, ?_⟩
  intro r outsideSP outsideFP
  have projectedReg : afterSave.readReg64 r = (entered s).readReg64 r :=
    (projection_read64 afterSave r).symm.trans
      ((congrArg (fun st : State => st.readReg64 r) cpuSave).trans (projection_read64 (entered s) r))
  have ready := regs r
  rw [if_neg outsideSP, if_neg outsideFP] at ready
  exact projectedReg.trans ready

set_option maxRecDepth 30000 in
private theorem save_facts {base : BitVec 64} {scope : BorrowScope} {s afterSave : State} {text : Region}
    (q : PreludeInput base scope s text)
    (cpuSave : CPUProjection afterSave = CPUProjection (entered s))
    (cellSave : SameCellsOn scope.protected (frameMem s 96#64) afterSave.mem) :
    AfterSave base scope s afterSave := by
  have survives (p : BitVec 64) (owned : scope.protected p) (outside : ¬(savedArea s.sp).Contains p) :
      afterSave.mem.cells p = s.mem.cells p :=
    (cellSave p owned).symm.trans (frameKeeps q.stack p outside)
  have codeSave := AfterSave.codePreserved q survives
  have initPlatform := verifierEntryPlatform s
  have platform := platformCompose initPlatform (Crypto.Ed25519.Sign.ARM64.Expander.platformFromProjection cpuSave)
  obtain ⟨savedPC, savedLive, savedSP, oldArgs⟩ := saveAbi q cpuSave
  exact ⟨savedPC, savedLive, savedSP, codeSave, oldArgs, platform, survives,
    entered_saved_slots q.stack q.privateStack cellSave⟩

set_option maxRecDepth 30000 in
private theorem save_scheduled {base : BitVec 64} {scope : BorrowScope} {s : State} {text : Region}
    (q : PreludeInput base scope s text) (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out, (∀ fpcr, Schedule env tick ⟨s, fpcr⟩ (entryTrace base s.sp) ⟨out, fpcr⟩) ∧
      AfterSave base scope s out := by
  obtain ⟨afterSave, runSave, cpuSave, cellSave⟩ :=
    entry_scheduled q.pc q.live q.code q.stack q.rootOwns q.privateStack env tick
  exact ⟨afterSave, runSave, save_facts q cpuSave cellSave⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem prelude_scheduled {base : BitVec 64} {scope : BorrowScope} {s : State} {text : Region}
    (q : PreludeInput base scope s text) (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ entry, (∀ fpcr, Schedule env tick ⟨s, fpcr⟩
      (entryTrace base s.sp ++ dispatchTrace .decode base (s.sp - 704#64)) ⟨entry, fpcr⟩) ∧
      PreparedDecode q entry := by
  obtain ⟨afterSave, runSave, saved⟩ := save_scheduled q env tick
  have savedPC := saved.pc
  have savedLive := saved.live
  have savedSP := saved.sp
  have codeSave := saved.code
  have survives := saved.survives
  have oldArgs := saved.args
  have textOwned := q.rootOwns
  have outsideStack (p : BitVec 64) (outside : ¬(localFrame s.sp).Contains p) :
      ¬(savedArea s.sp).Contains p := fun hit => outside ((q.stack.slice 1824 96 (by decide)).2.1 p hit)
  obtain ⟨entry, events, run, _, cpu, cells, accesses, trace⟩ :=
    dispatch_scheduled .decode savedPC savedLive codeSave textOwned env ((tick + (entryTrace base s.sp).length))
  have runEntry (fpcr) : Schedule env (tick + (entryTrace base s.sp).length)
      ⟨afterSave, fpcr⟩ (dispatchTrace .decode base (s.sp - 704#64)) ⟨entry, fpcr⟩ := by
    rw [← savedSP, ← trace]
    exact Schedule.ofLocal run accesses fpcr
  have ownRun (fpcr) := (runSave fpcr).append (runEntry fpcr)
  have afterStack := Schedule_keepsVerifierStack (ownRun 0) q.privateStack q.stack
  have dataReg (r : Reg) : entry.readReg64 r = (childEntry .decode afterSave).readReg64 r := by
    rw [← projection_read64 entry, cpu, projection_read64]
  have dec := decoder_entry base afterSave savedPC
  rw [← dispatchDecoder] at dec
  have args := decoderNativeArgs afterSave
  have entrySP : entry.sp = s.sp - 704#64 := (congrArg State.sp cpu).trans (dec.2.2.2.trans savedSP)
  have key : entry.readReg64 .x0 = s.readReg64 .x0 :=
    (dataReg _).trans (args.1.trans (oldArgs _ (by decide) (by decide)))
  have output : entry.readReg64 .x1 = entry.sp :=
    (dataReg _).trans (args.2.1.trans (savedSP.trans entrySP.symm))
  have unchanged (p : BitVec 64) (owned : scope.protected p) (apart : ¬(savedArea s.sp).Contains p) :
      entry.mem.cells p = s.mem.cells p := (cells p owned).symm.trans (survives p owned apart)
  have keyArea : inputArea entry = inputArea s := by simp only [inputArea, key]
  have keyUnchanged (p : BitVec 64) (hit : (inputArea entry).Contains p) :
      entry.mem.cells p = s.mem.cells p := by
    rw [keyArea] at hit
    exact unchanged p (q.keyOwned p hit) (outsideStack p (fun held => q.keyApart p ⟨held, hit⟩))
  have keyRead (p : BitVec 64) (hit : (inputArea entry).Contains p) :
      entry.mem.canRead p 1 = true := by
    refine (canRead_cells_eq _ _ p 1 ?_).trans (q.keyRead p (keyArea ▸ hit))
    intro i fits
    have : i = 0 := by omega
    subst i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using keyUnchanged p hit
  have keyValue : rawEncoding entry = rawEncoding s := by
    simp only [rawEncoding, fieldAt, key]
    congr 1
    apply Crypto.X25519.Invert.ARM64.readWords_of_cells
    intro i fits
    exact keyUnchanged _ (keyArea ▸ caller_region_contains_offset _ q.keyValid i fits)
  have code := q.decoder.transfer (fun p hit => unchanged p (q.textOwned p hit)
    (outsideStack p (fun held => q.textApart p ⟨held, hit⟩)))
  have align : (base + 0xde0#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (base.toNat + 3552) % (2^64) % 8 = 0
    have := q.baseAlign
    omega
  have geom := decoder_geometry entrySP afterStack output align code q.textApart (keyArea.symm ▸ q.keyValid)
    (keyArea.symm ▸ q.keyApart) keyRead
  have owns := decoder_ownership entrySP afterStack output code q.textOwned q.privateStack (keyArea.symm ▸ q.keyOwned)
  have p2 := Crypto.Ed25519.Sign.ARM64.Expander.platformFromProjection cpu
  have platform := platformCompose (platformCompose saved.platform (decoderPlatform afterSave)) p2
  refine ⟨entry, ownRun, ⟨?_, (dataReg _).trans dec.2.1, ?_, entrySP, key, output, ?_, platform,
    afterStack, unchanged, ?_, keyValue, geom, owns⟩⟩
  · exact (congrArg State.pc cpu).trans dec.1
  · have jump := Crypto.Ed25519.PublicKey.ARM64.linkedBranch_effect
      (runDecoded (stageSetup .decode) afterSave) (callDelta .decode)
    exact (congrArg State.status cpu).trans (jump.status.trans ((stage_arguments .decode afterSave).1.trans savedLive))
  · exact ⟨(dataReg _).trans (args.2.2.1.trans (oldArgs _ (by decide) (by decide))),
      (dataReg _).trans (args.2.2.2.1.trans (oldArgs _ (by decide) (by decide))),
      (dataReg _).trans (args.2.2.2.2.1.trans (oldArgs _ (by decide) (by decide))),
      (dataReg _).trans (args.2.2.2.2.2.trans (oldArgs _ (by decide) (by decide)))⟩
  · intro i
    refine (Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ ?_).trans (saved.saves i)
    intro j
    have slice := q.stack.slice 1824 96 (by decide)
    have tail : savedArea s.sp = (⟨s.sp - 96#64, 96⟩ : Region) := stackRegion_slice s.sp 1920 1824 96 (by decide)
    have fits : 8 * i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have validSaved : (savedArea s.sp).Valid := slice.1
    have present := caller_region_contains_offset _ (tail ▸ validSaved) (8 * i.val + j.val) fits
    have contained : (savedArea s.sp).Contains
        (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val + j.val)) := by
      rw [tail]
      exact present
    exact (cells _ (.inr (q.privateStack _ (slice.2.1 _ contained)))).symm

end Crypto.Ed25519.Verify.ARM64
