import Proofs.Ed25519PublicKey.ARM64CallerSHAFinalEntry

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded cells_write8_outside allPerm_write8)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

theorem finalPath_linked {base : Word} {s t : Arm64.State} (r : FinalPath base s t) : LinkedPath s t := by
  obtain ⟨instructions, _, path, forms⟩ := r
  have linkForms : instructions.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i h
    simp [linkedInstruction, List.all_eq_true.mp forms i h]
  exact LinkedPath.from path linkForms

private theorem finalRunning {s out es} (r : LinkedReplay s es out) : out.status = .Running := by
  induction r with
  | nil _ active => exact active
  | step _ _ _ _ _ ih => exact ih

private theorem write8_keepsWrite (m : Arm64.Memory) (p q : Word) (v : BitVec 8) (n : Nat) :
    (m.write8 p v).canWrite q n = m.canWrite q n := by
  unfold Arm64.Memory.canWrite
  rw [allPerm_write8]

private theorem padCountApart (s : Arm64.State) (buf : s.readReg64 .x21 = s.readReg64 .x19 + 72#64) (j : Fin 8) :
    128 ≤ (s.readReg64 .x19 + 64#64 + BitVec.ofNat 64 j.val - s.readReg64 .x21).toNat := by
  rw [buf, BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add,
    show s.readReg64 .x19 + 72#64 = s.readReg64 .x19 + BitVec.ofNat 64 72 from rfl,
    shifted_delta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := j.isLt; omega : 64 + j.val < 2^64), Nat.mod_eq_of_lt (by decide : 72 < 2^64)]
  rw [Nat.mod_eq_of_lt (by have := j.isLt; omega : 2^64 - 72 + (64 + j.val) < 2^64)]
  omega

private theorem countOutsideMarker (s : Arm64.State) (p : Word)
    (far : 128 ≤ (p - s.readReg64 .x21).toNat) : p ≠ s.readReg64 .x21 + 32#64 := by
  intro eq
  rw [eq, Crypto.ARM64.Imported.address_delta] at far
  exact (by decide : ¬128 ≤ (32#64).toNat) far

private theorem padBeforeLength_trace {base : Word} {s : Arm64.State}
    (marker : SeedMarkerGrants s)
    (write : ∀ i, 33 ≤ i → i < 128 → (markerRun s).mem.canWrite
      ((markerRun s).readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (pc : s.pc = base + 40#64) (text : (seedFinalProgram base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedPath s (finalPadSkipped s) ∧
      (finalPadSkipped s).readReg64 .x19 = s.readReg64 .x19 ∧
      (finalPadSkipped s).readReg64 .x21 = s.readReg64 .x21 ∧
      ∀ p, 128 ≤ (p - s.readReg64 .x21).toNat → (finalPadSkipped s).mem.cells p = s.mem.cells p := by
  let marked := markerRun s
  let finish := seedZeroPrefix marked 95
  have m := seedMarker_effect s marker
  have markerText : checkStraightLine seedFinalProgram 40 seedMarkerCode = true := by decide +kernel
  have front : FinalPath base s marked := FinalPath.fragment markerText pc text (m.status.trans live)
  have markPC : marked.pc = base + 60#64 := by
    rw [show marked.pc = _ from m.pc, pc, BitVec.add_assoc]
    rfl
  obtain ⟨body, bodyPC⟩ := zeroSeedBuffer_replays base marked markPC (front.keepCode text)
    (m.status.trans live) m.cursor write
  have z := seedZeroPrefix_effect marked m.cursor write 95 (by decide)
  have test := zeroTest_effect finish ⟨128, by decide⟩ z.cursor
  have nextReg (r : Arm64.Reg) : (finalPadRun s).readReg64 r = finish.readReg64 r := by
    change (runDecoded zeroTestCode finish).readReg64 r = finish.readReg64 r
    cases r <;> simp [Arm64.State.readReg64, test.regs, test.stack]
  have count := (nextReg .x9).trans (z.count.trans m.count)
  have skip := seedSkip_effect (finalPadRun s) count
  have guard : FinalPath base (finalPadRun s) (finalPadSkipped s) :=
    FinalPath.fragment seedCompressionCall_decodes.1 bodyPC (body.keepCode (front.keepCode text))
      (skip.status.trans (test.status.trans (z.status.trans (m.status.trans live))))
  refine ⟨(finalPath_linked front).trans ((finalPath_linked body).trans (finalPath_linked guard)),
    skip.context.trans ((nextReg .x19).trans (z.context.trans m.context)),
    skip.buffer.trans ((nextReg .x21).trans (z.buffer.trans m.buffer)), ?_⟩
  intro p far
  have dist : 128 ≤ (p - marked.readReg64 .x21).toNat := by
    rw [show marked.readReg64 .x21 = _ from m.buffer]
    exact far
  have before : (finalPadSkipped s).mem = finish.mem := skip.memory.trans test.mem
  have markerMem : marked.mem = s.mem.write8 (s.readReg64 .x21 + 32#64) 128 := m.memory
  exact (congrArg (fun mem : Arm64.Memory => mem.cells p) before).trans
    ((z.outside p (.inr dist)).trans ((congrArg (fun mem : Arm64.Memory => mem.cells p) markerMem).trans
      (cells_write8_outside _ _ _ _ (countOutsideMarker s p far))))

set_option maxRecDepth 8192 in
theorem seedFinal_padPlacement {base : Word} {s : Arm64.State}
    (marker : SeedMarkerGrants s) (buf : s.readReg64 .x21 = s.readReg64 .x19 + 72#64)
    (unitWrite : ∀ i, 33 ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (high : s.mem.canWrite (s.readReg64 .x21 + 112#64) 8 = true)
    (low : s.mem.canWrite (s.readReg64 .x21 + 120#64) 8 = true)
    (pc : s.pc = base + 40#64) (text : (seedFinalProgram base).CodeLoaded s.mem) (live : s.status = .Running) :
    SeedPadPlacement s := by
  have m := seedMarker_effect s marker
  have zeroWrite (i : Nat) (lo : 33 ≤ i) (hi : i < 128) :
      (markerRun s).mem.canWrite ((markerRun s).readReg64 .x21 + BitVec.ofNat 64 i) 1 = true := by
    rw [show (markerRun s).mem = _ from m.memory, write8_keepsWrite,
      show (markerRun s).readReg64 .x21 = _ from m.buffer]
    exact unitWrite i lo hi
  obtain ⟨⟨_, replay⟩, ctx, buffer, frame⟩ := padBeforeLength_trace marker zeroWrite pc text live
  refine ⟨marker, zeroWrite, ?_⟩
  refine ⟨?_, ctx.symm ▸ replay.keepsReadable _ _ marker.read,
    buffer.symm ▸ replay.keepsWritable _ _ high, buffer.symm ▸ replay.keepsWritable _ _ low⟩
  rw [ctx, ← marker.count]
  apply read64_eq_of_cells
  intro j
  exact frame _ (padCountApart s buf j)

structure CallerSHAPadded (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  path : LinkedPath s (finalPadLength (finalStarted (callerSHAFinalState windows s)))
  code : (seedFinalProgram (base + 832#64 + expandHashOffset windows + 384#64)).CodeLoaded
    (finalPadLength (finalStarted (callerSHAFinalState windows s))).mem
  pc : (finalPadLength (finalStarted (callerSHAFinalState windows s))).pc =
    base + 832#64 + expandHashOffset windows + 384#64 + 152#64
  running : (finalPadLength (finalStarted (callerSHAFinalState windows s))).status = .Running
  stack : (finalPadLength (finalStarted (callerSHAFinalState windows s))).sp = s.sp - 848#64
  context : (finalPadLength (finalStarted (callerSHAFinalState windows s))).readReg64 .x19 = s.sp - 752#64
  buffer : (finalPadLength (finalStarted (callerSHAFinalState windows s))).readReg64 .x21 = s.sp - 680#64
  padding : SeedPadPlacement (finalStarted (callerSHAFinalState windows s))

private theorem finalCountAtStart (s : Arm64.State) (frame : SeedFrameGrants s)
    (ctx : s.readReg64 .x0 = s.sp) (count : s.mem.read64 (s.sp + 64#64) = 32#64) :
    (finalStarted s).mem.read64 ((finalStarted s).readReg64 .x19 + 64#64) = 32#64 := by
  have same := (finalStart_effect s frame).1.trans ctx
  have memory : (finalStarted s).mem = (finalSaved s).mem := (finalArgs_effect (finalSaved s)).memory
  rw [memory, same]
  exact (seedFrame_keepsWordAbove .finalize s frame 64 (by decide)).trans count

set_option maxRecDepth 8192 in
theorem publicKey_shaPadded {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (stage : CallerSHAFinalEntry windows base s)
    (length : (callerSHAFinalState windows s).mem.read64 ((callerSHAFinalState windows s).sp + 64#64) = 32#64) :
    CallerSHAPadded windows base s := by
  let final := callerSHAFinalState windows s
  let pad := finalStarted final
  have ctx : final.readReg64 .x0 = final.sp := stage.context.trans stage.stack.symm
  have args := finalStart_effect final stage.frame
  have padCtx : pad.readReg64 .x19 = s.sp - 752#64 := args.1.trans stage.context
  have padBuf : pad.readReg64 .x21 = s.sp - 680#64 := by
    rw [show pad.readReg64 .x21 = _ from args.2.2, stage.context,
      show 752#64 = 680#64 + 72#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have relation : pad.readReg64 .x21 = pad.readReg64 .x19 + 72#64 :=
    args.2.2.trans (congrArg (· + 72#64) args.1.symm)
  obtain ⟨start, pc, awake⟩ := finalStart_replays (base + 832#64 + expandHashOffset windows + 384#64) final
    stage.frame stage.pc stage.text stage.running
  have toPad : LinkedPath s pad := stage.path.trans (finalPath_linked start)
  obtain ⟨es, native⟩ := toPad
  have canWrite (i bytes : Nat) (fits : i + bytes ≤ 128) :
      pad.mem.canWrite (pad.readReg64 .x21 + BitVec.ofNat 64 i) bytes = true := by
    rw [padBuf, inStack s.sp 680 824 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    apply native.keepsWritable
    have grant := publicKey_stackGrants windows s call.available call.read call.stable call.write
      (824 + i) bytes (by omega)
    cases windows <;> exact grant.2
  have countRead : pad.mem.canRead (pad.readReg64 .x19 + 64#64) 8 = true := by
    rw [padCtx, inStack s.sp 752 752 (by decide), BitVec.add_assoc]
    apply native.keepsReadable
    have grant := publicKey_stackGrants windows s call.available call.read call.stable call.write
      816 8 (by decide)
    cases windows <;> exact grant.1
  have mark : SeedMarkerGrants pad := ⟨finalCountAtStart final stage.frame ctx length, countRead, canWrite 32 1 (by decide)⟩
  have text := start.keepCode stage.text
  have padding := seedFinal_padPlacement mark relation (fun i _ hi => canWrite i 1 (by omega))
    (canWrite 112 8 (by decide)) (canWrite 120 8 (by decide)) pc text awake
  obtain ⟨padded, exitPC⟩ := finalPadLength_replays _ pad padding pc text awake
  have fromRoot : LinkedPath s pad := ⟨es, native⟩
  have front : pad.sp = final.sp - 96#64 :=
    (finalArgs_effect (finalSaved final)).stack.trans
      (by simpa only [SeedRoutine.locals, BitVec.sub_zero] using (seedFrame_enter .finalize final stage.frame).stack)
  have stack : (finalPadLength pad).sp = s.sp - 848#64 := by
    rw [finalPadLength_stack pad padding, front, stage.stack, BitVec.sub_sub]
    rfl
  have regs := finalPadLength_pointers pad padding
  have loaded := padded.keepCode text
  have steps := finalPath_linked padded
  obtain ⟨events, run⟩ := steps
  exact ⟨fromRoot.trans ⟨events, run⟩, loaded, exitPC, finalRunning run,
    stack, regs.1.trans padCtx, regs.2.2.trans padBuf, padding⟩

end Crypto.Ed25519.PublicKey.ARM64
