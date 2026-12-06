import Proofs.Ed25519PublicKey.ARM64CallerSHAUpdateCopy

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private theorem savedWord (s : Arm64.State) (i : Fin 12) :
    (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) :=
  writeWords_word _ _ _ 12 i.val i.isLt (by decide)

private theorem saveDist {root : Word} (off len : Nat) (bound : off < 96) (data : len = 64 ∨ len = 72) :
    32 ≤ (root - 96#64 + BitVec.ofNat 64 off - (root + BitVec.ofNat 64 len)).toNat := by
  have address : root + BitVec.ofNat 64 len = root - 96#64 + BitVec.ofNat 64 (96 + len) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 96 = 96#64 from rfl, BitVec.sub_add_cancel]
  rw [address, shifted_delta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : 96 + len < 2^64)]
  rw [Nat.mod_eq_of_lt (by omega : 2^64 - (96 + len) + off < 2^64)]
  omega

private theorem statusView (s : Arm64.State) :
    let out := runDecoded seedStatusZero s
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := ⟨rfl, rfl, rfl⟩

private theorem updateReturnShape (s : Arm64.State) :
    let out := updateReturning s
    out.mem = (updateCopied s).mem ∧ out.sp = (updateCopied s).sp ∧ out.status = (updateCopied s).status :=
  statusView (updateCopied s)

private theorem copiedFrame (s : Arm64.State) (access : SeedCopyGrants s)
    (p : Word) (outside : 32 ≤ (p - s.readReg64 .x11).toNat) :
    (copySeedBuffer s).mem.cells p = s.mem.cells p :=
  (copySeedBuffer_data s access).2.2 p outside

attribute [local irreducible] updateCopyStart

set_option maxRecDepth 8192 in
private theorem updateCopied_frame (s : Arm64.State) (access : SeedCopyGrants (updateCopyStart s))
    (p : Word) (outside : 32 ≤ (p - (updateCopyStart s).readReg64 .x11).toNat) :
    (updateCopied s).mem.cells p = (updateCopyStart s).mem.cells p := by
  unfold updateCopied
  exact copiedFrame (updateCopyStart s) access p outside

attribute [local irreducible] updateCopied updateReturning

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem updateSavedBytes {s : Arm64.State} (frame : SeedFrameGrants s)
    (grants : UpdateFrontGrants (updateSaved s)) (access : SeedCopyGrants (updateCopyStart s))
    (ctx : (updateSaved s).readReg64 .x0 = s.sp)
    (target : (updateCopyStart s).readReg64 .x11 = s.sp + 72#64)
    (off : Nat) (fits : off < 96) :
    (updateReturning s).mem.cells (s.sp - 96#64 + BitVec.ofNat 64 off) =
      (frameMem s 96#64).cells (s.sp - 96#64 + BitVec.ofNat 64 off) := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 off
  have outsideCopy : 32 ≤ (p - (updateCopyStart s).readReg64 .x11).toNat := by
    rw [target]
    exact saveDist off 72 fits (.inr rfl)
  have raw := updateFront_effect (updateSaved s) grants
  have tail := updateTail_effect (updateFrontDone s) raw.count
  have copyMem : (updateCopyStart s).mem =
      (updateSaved s).mem.write64 (s.sp + 64#64) 32#64 := by
    have start : (updateCopyStart s).mem = (updateFrontDone s).mem := by unfold updateCopyStart; exact tail.memory
    rw [start,
      show (updateFrontDone s).mem = _ from raw.memory, ctx]
  have keepCount : 8 ≤ (p - (s.sp + 64#64)).toNat :=
    (by decide : 8 ≤ 32).trans (saveDist off 64 fits (.inl rfl))
  have savedMem : (updateSaved s).mem = frameMem s 96#64 := (seedFrame_enter .update s frame).memory
  exact (congrArg (fun m : Arm64.Memory => m.cells p) (updateReturnShape s).1).trans
    ((updateCopied_frame s access p outsideCopy).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) copyMem).trans
        ((write64_cells_outside _ _ _ _ keepCount).trans (congrArg (fun m : Arm64.Memory => m.cells p) savedMem))))

private theorem updateRegisterRestoreWord (s : Arm64.State) (frame : SeedFrameGrants s)
    (front : UpdateFrontGrants (updateSaved s)) (access : SeedCopyGrants (updateCopyStart s))
    (context : (updateSaved s).readReg64 .x0 = s.sp)
    (target : (updateCopyStart s).readReg64 .x11 = s.sp + 72#64) (i : Fin 12) :
    (updateReturning s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  rw [← savedWord s i]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact updateSavedBytes (s := s) frame front access context target _ (by have := i.isLt; have := j.isLt; omega)

private theorem updateReturnControl {s : Arm64.State} (frame : SeedFrameGrants s)
    (front : UpdateFrontGrants (updateSaved s)) (access : SeedCopyGrants (updateCopyStart s)) :
    (updateReturning s).sp = s.sp - 96#64 ∧ (updateReturning s).status = s.status := by
  have saved := seedFrame_enter .update s frame
  have raw := updateFront_effect (updateSaved s) front
  have args := updateTail_effect (updateFrontDone s) raw.count
  let c := updateCopyStart s
  have cStack : c.sp = (updateFrontDone s).sp := by unfold c updateCopyStart; exact args.stack
  have cStatus : c.status = (updateFrontDone s).status := by unfold c updateCopyStart; exact args.status
  have body := seedCopyPrefix_effect c access 32 (by decide)
  have endTest := seedCopyTest_effect (seedCopyPrefix c 32)
  have stack : (updateCopied s).sp = c.sp := by unfold updateCopied; exact endTest.stack.trans body.stack
  have status : (updateCopied s).status = c.status := by unfold updateCopied; exact endTest.status.trans body.status
  exact ⟨(updateReturnShape s).2.1.trans (stack.trans (cStack.trans (raw.stack.trans
      (by simpa only [SeedRoutine.locals, BitVec.sub_zero] using saved.stack)))),
    (updateReturnShape s).2.2.trans (status.trans (cStatus.trans (raw.status.trans saved.status)))⟩

attribute [local irreducible] wrapperUpdateEntry updateSaved

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem publicKey_shaUpdatePlacement {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (stage : CallerSHAUpdateStage windows base s) :
    SeedUpdatePlacement (callerSHAUpdateState windows s) := by
  let up := callerSHAUpdateState windows s
  obtain ⟨pref, access⟩ := publicKey_shaUpdateCopyGrants call stage
  have control := updateReturnControl stage.frame stage.front access
  have ctx : (updateSaved up).readReg64 .x0 = up.sp := stage.context.trans stage.stack.symm
  have targetRoot := (updateCopyOperands stage).2.1
  have target : (updateCopyStart up).readReg64 .x11 = up.sp + 72#64 := by
    rw [targetRoot, stage.stack, show 752#64 = 680#64 + 72#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have slot : up.sp - 96#64 = s.sp - 848#64 := by rw [stage.stack, BitVec.sub_sub]; rfl
  have atCopy : LinkedPath s (updateCopyStart up) := stage.path.trans (updatePrefixPath pref)
  obtain ⟨_, replay⟩ := atCopy
  have afterCopy := seedCopyPrefix_effect (updateCopyStart up) access 32 (by decide)
  have keepEnd : (updateCopied up).mem = (seedCopyPrefix (updateCopyStart up) 32).mem := by
    unfold updateCopied
    exact (seedCopyTest_effect (seedCopyPrefix (updateCopyStart up) 32)).memory
  refine ⟨stage.frame, stage.front, access, stage.frame.bottom, ?_, ?_, ?_, control.2⟩
  · simpa only [SeedRoutine.locals, BitVec.sub_zero] using control.1
  · intro i
    rw [(updateReturnShape up).1, show (updateCopied up).mem = _ from keepEnd]
    apply afterCopy.read
    apply replay.keepsReadable
    rw [slot, inStack s.sp 848 656 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    have grant := publicKey_stackGrants windows s call.available call.read call.stable call.write
      (656 + 8 * i.val) 8 (by have := i.isLt; omega)
    cases windows <;> exact grant.1
  · exact updateRegisterRestoreWord up stage.frame stage.front access ctx target

end Crypto.Ed25519.PublicKey.ARM64
