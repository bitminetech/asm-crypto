import Proofs.Ed25519PublicKey.ARM64CallerSHADigest

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private theorem finalStoreState (s : Arm64.State) :
    (finalReturning s).mem = s.mem ∧ (finalReturning s).sp = s.sp ∧ (finalReturning s).status = s.status :=
  ⟨rfl, rfl, rfl⟩

private theorem finalSlotDistance (root : Word) (off : Fin 96) (down : Nat) (extent : down ≤ 1504) :
    (root - 848#64 + BitVec.ofNat 64 off.val - (root - BitVec.ofNat 64 down)).toNat =
      (2^64 - (1504 - down) + (656 + off.val)) % 2^64 := by
  rw [inStack root 848 656 (by decide), inStack root down (1504 - down) (by omega),
    BitVec.add_assoc, ← show BitVec.ofNat 64 656 = 656#64 from rfl, ← BitVec.ofNat_add,
    shifted_delta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := off.isLt; omega : 656 + off.val < 2^64),
    Nat.mod_eq_of_lt (by omega : 1504 - down < 2^64)]

private theorem finalSlotDistance_fixed (root : Word) (off : Fin 96) :
    let p := root - 848#64 + BitVec.ofNat 64 off.val
    640 ≤ (p - (root - 1488#64)).toNat ∧
    64 ≤ (p - (root - 752#64)).toNat ∧
    128 ≤ (p - (root - 680#64)).toNat ∧
    64 ≤ (p - (root - 288#64)).toNat := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [finalSlotDistance root off 1488 (by decide)]
    rw [show 2^64 - (1504 - 1488) + (656 + off.val) = 2^64 + (640 + off.val) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega
  · rw [finalSlotDistance root off 752 (by decide), Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega
  · rw [finalSlotDistance root off 680 (by decide), Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega
  · rw [finalSlotDistance root off 288 (by decide), Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega

private theorem finalStarted_geometry (s : Arm64.State) (f : SeedFrameGrants s) :
    (finalStarted s).sp = s.sp - 96#64 ∧ (finalStarted s).mem = frameMem s 96#64 := by
  have frame := seedFrame_enter .finalize s f
  have args := finalArgs_effect (finalSaved s)
  exact ⟨args.stack.trans (by simpa only [SeedRoutine.locals, BitVec.sub_zero] using frame.stack), args.memory.trans frame.memory⟩

private theorem finalSaveBytes {base : Word} (root : Word) (fin : Arm64.State)
    (frame : SeedFrameGrants fin) (body : FinalBodyPlacement base (finalStarted fin))
    (stackIn : fin.sp = root - 752#64) (ctxIn : fin.readReg64 .x0 = root - 752#64)
    (dest : (finalEmitStart (finalStarted fin)).readReg64 .x20 = root - 288#64)
    (off : Fin 96) :
    (finalEmitted (finalStarted fin)).mem.cells
      (root - 848#64 + BitVec.ofNat 64 off.val) =
      (frameMem fin 96#64).cells (root - 848#64 + BitVec.ofNat 64 off.val) := by
  let start := finalStarted fin
  let p := root - 848#64 + BitVec.ofNat 64 off.val
  have shape := finalStarted_geometry fin frame
  have ptr := finalStart_effect fin frame
  have spaces := finalSlotDistance_fixed root off
  have stack : start.sp - 640#64 = root - 1488#64 := by
    rw [show start.sp = _ from shape.1, stackIn, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have buffer : start.readReg64 .x21 = root - 680#64 := by
    rw [show start.readReg64 .x21 = _ from ptr.2.2, ctxIn,
      show 752#64 = 680#64 + 72#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have ctx := ptr.1.trans ctxIn
  have comp := finalCompression_keepsOutside start body p (stack.symm ▸ spaces.1)
    (ctx.symm ▸ spaces.2.1) (buffer.symm ▸ spaces.2.2.1)
  have emit := finalEmit_keepsOutside start body.digest p (dest.symm ▸ spaces.2.2.2)
  exact emit.trans (comp.trans (congrArg (fun m : Arm64.Memory => m.cells p) shape.2))

private theorem sameSavedWord {outside saved : Arm64.Memory} (base : Word)
    (kept : ∀ off : Fin 96, outside.cells (base + BitVec.ofNat 64 off.val) =
      saved.cells (base + BitVec.ofNat 64 off.val)) (i : Fin 12) :
    outside.read64 (base + BitVec.ofNat 64 (8 * i.val)) =
      saved.read64 (base + BitVec.ofNat 64 (8 * i.val)) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact kept ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

theorem finalWordFromCells (s : Arm64.State) (out : Arm64.Memory)
    (kept : ∀ off : Fin 96, out.cells (s.sp - 96#64 + BitVec.ofNat 64 off.val) =
      (frameMem s 96#64).cells (s.sp - 96#64 + BitVec.ofNat 64 off.val))
    (i : Fin 12) :
    out.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) :=
  (sameSavedWord (s.sp - 96#64) kept i).trans
    (writeWords_word s.mem (s.sp - 96#64) (fun k => s.readReg64 (savedRegister k)) 12 i.val i.isLt (by decide))

theorem keptAtFrame (source target : Arm64.Memory) (a b : Word) (eq : a = b)
    (keep : ∀ off : Fin 96, source.cells (b + BitVec.ofNat 64 off.val) = target.cells (b + BitVec.ofNat 64 off.val)) :
    ∀ off : Fin 96, source.cells (a + BitVec.ofNat 64 off.val) = target.cells (a + BitVec.ofNat 64 off.val) :=
  eq.symm ▸ keep

private theorem finalSlotsRoot (root : Word) : root - 752#64 - 96#64 = root - 848#64 := by
  rw [BitVec.sub_sub]
  rfl

set_option maxRecDepth 8192 in
private theorem finalSaveCellsAtFrame {base : Word} (root : Word) (fin : Arm64.State)
    (frame : SeedFrameGrants fin) (body : FinalBodyPlacement base (finalStarted fin))
    (stackIn : fin.sp = root - 752#64) (ctxIn : fin.readReg64 .x0 = root - 752#64)
    (dest : (finalEmitStart (finalStarted fin)).readReg64 .x20 = root - 288#64) :
    ∀ off : Fin 96, (finalEmitted (finalStarted fin)).mem.cells
        (fin.sp - 96#64 + BitVec.ofNat 64 off.val) =
      (frameMem fin 96#64).cells (fin.sp - 96#64 + BitVec.ofNat 64 off.val) := by
  have slot : fin.sp - 96#64 = root - 848#64 :=
    (congrArg (fun p : Word => p - 96#64) stackIn).trans (finalSlotsRoot root)
  exact keptAtFrame _ _ _ _ slot (finalSaveBytes root fin frame body stackIn ctxIn dest)

set_option maxRecDepth 8192 in
private theorem finalSaveWord {base : Word} (root : Word) (fin : Arm64.State)
    (frame : SeedFrameGrants fin) (body : FinalBodyPlacement base (finalStarted fin))
    (stackIn : fin.sp = root - 752#64) (ctxIn : fin.readReg64 .x0 = root - 752#64)
    (dest : (finalEmitStart (finalStarted fin)).readReg64 .x20 = root - 288#64) (i : Fin 12) :
    (finalEmitted (finalStarted fin)).mem.read64 (fin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      fin.readReg64 (savedRegister i.val) :=
  finalWordFromCells fin _ (finalSaveCellsAtFrame root fin frame body stackIn ctxIn dest) i

private theorem finalRunning {s out es} (r : LinkedReplay s es out) : out.status = .Running := by
  induction r with
  | nil _ active => exact active
  | step _ _ _ _ _ ih => exact ih

set_option maxRecDepth 8192 in
theorem publicKey_shaFinalPlacement {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (stage : CallerSHAFinalEntry windows base s)
    (digest : CallerSHADigestStage windows base s) :
    SeedFinalPlacement (base + 832#64 + expandHashOffset windows + 384#64) (callerSHAFinalState windows s) := by
  let fin := callerSHAFinalState windows s
  let start := finalStarted fin
  let emit := finalEmitStart start
  let out := finalEmitted start
  let fb := base + 832#64 + expandHashOffset windows + 384#64
  have control := finalStarted_geometry fin stage.frame
  obtain ⟨initial, pc, alive⟩ := finalStart_replays fb fin stage.frame stage.pc stage.text stage.running
  obtain ⟨ready, branch, block, finish, _, _⟩ := finalBody_replays fb start digest.body pc (initial.keepCode stage.text) alive
  have forms : [compressionBL].all linkedInstruction = true := by decide +kernel
  have finalPath : LinkedPath s out := stage.path.trans ((finalPath_linked initial).trans
    ((finalPath_linked ready).trans ((LinkedPath.from branch forms).trans ((blockLinked block).trans (finalPath_linked finish)))))
  obtain ⟨_, native⟩ := finalPath
  have returned := finalStoreState out
  have slot : fin.sp - 96#64 = s.sp - 848#64 := by rw [stage.stack, BitVec.sub_sub]; rfl
  have prep := runOneBlock_result (finalBlockEntry start) digest.body.words
  have leaveSP : (finalBlockReturned start).sp = start.sp :=
    prep.stack.trans ((finalBlock_callView start).stack.trans (finalPadLength_stack start digest.body.padding))
  have initSP (s : Arm64.State) : (runDecoded digestInitialize s).sp = s.sp := rfl
  have cursorSP : emit.sp = start.sp := (initSP (finalBlockReturned start)).trans leaveSP
  have emitted := emitDigest_effect emit digest.body.digest 8 (by decide)
  have allSP : (finalReturning out).sp = fin.sp - 96#64 :=
    returned.2.1.trans (emitted.stack.trans (cursorSP.trans control.1))
  have done := finalRunning native
  refine ⟨stage.frame, digest.body, stage.frame.bottom, ?_, ?_, ?_,
    returned.2.2.trans (done.trans stage.running.symm)⟩
  · simpa only [SeedRoutine.locals, BitVec.sub_zero] using allSP
  · intro i
    rw [returned.1, slot, inStack s.sp 848 656 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    apply native.keepsReadable
    have grant := publicKey_stackGrants windows s call.available call.read call.stable call.write (656 + 8 * i.val) 8
      (by have := i.isLt; omega)
    cases windows <;> exact grant.1
  · intro i
    have same := congrArg (fun m : Arm64.Memory => m.read64 (fin.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))) returned.1
    exact same.trans (finalSaveWord s.sp fin stage.frame digest.body stage.stack stage.context digest.destination i)

end Crypto.Ed25519.PublicKey.ARM64
