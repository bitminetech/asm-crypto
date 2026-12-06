import Proofs.Ed25519PublicKey.ARM64CallerSHAInit
import Proofs.SHA512Block.ARM64SeedWrapperDescriptor
import Proofs.SHA512Block.ARM64SeedInitTrace
import Proofs.SHA512Block.ARM64SeedFrameAbove

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

abbrev callerSHAUpdateState (windows : Bool) (s : Arm64.State) :=
  wrapperUpdateEntry (callerSHAState windows s)

structure CallerSHAUpdateStage (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  path : LinkedPath s (callerSHAUpdateState windows s)
  text : (SeedRoutine.update.image (base + 832#64 + expandHashOffset windows + 160#64)).CodeLoaded
    (callerSHAUpdateState windows s).mem
  entry : (callerSHAUpdateState windows s).pc = base + 832#64 + expandHashOffset windows + 160#64
  running : (callerSHAUpdateState windows s).status = .Running
  stack : (callerSHAUpdateState windows s).sp = s.sp - 752#64
  frame : SeedFrameGrants (callerSHAUpdateState windows s)
  context : (updateSaved (callerSHAUpdateState windows s)).readReg64 .x0 = s.sp - 752#64
  descriptor : (updateSaved (callerSHAUpdateState windows s)).readReg64 .x1 = s.sp - 448#64
  front : UpdateFrontGrants (updateSaved (callerSHAUpdateState windows s))
  sourceOffset : (updateSaved (callerSHAUpdateState windows s)).mem.read64
    ((updateSaved (callerSHAUpdateState windows s)).readReg64 .x1 + 8#64) = 24#64

private theorem initializedCount (s : Arm64.State) (ready : Crypto.SHA512.ARM64.Operands (wrapperInitEntry s)) :
    (wrapperInitialized s).mem.read64 ((wrapperInitEntry s).sp + 64#64) = 0#64 := by
  have effect := (Crypto.SHA512.ARM64.arm_effect (wrapperInitEntry s) ready).1
  rw [show (wrapperInitialized s).mem = _ from effect, Crypto.SHA512.ARM64.buffer, initContext]
  exact writeWords_word _ _ _ 9 8 (by decide) (by decide)

private theorem updateArgs_mem (s : Arm64.State) :
    (wrapperCallee .update (runDecoded wrapperUpdateArgs s)).mem = s.mem := rfl

private theorem updateMem (s : Arm64.State) : (wrapperUpdateEntry s).mem = (wrapperInitialized s).mem :=
  updateArgs_mem (wrapperInitialized s)

private theorem updatePC {base : Word} {s : Arm64.State}
    (pc : (wrapperInitialized s).pc = base + 48#64) : (wrapperUpdateSite s).pc = base + 56#64 := by
  rw [show (wrapperUpdateSite s).pc = _ from (nextArguments_control (wrapperInitialized s)).1.1,
    pc, BitVec.add_assoc]
  rfl

private theorem updatePathFromInit {base : Word} {s : Arm64.State}
    (code : (seedWrapperProgram base).CodeLoaded (wrapperInitialized s).mem)
    (pc : (wrapperInitialized s).pc = base + 48#64)
    (live : (wrapperInitialized s).status = .Running) :
    LinkedPath (wrapperInitialized s) (wrapperUpdateEntry s) ∧
      (wrapperUpdateEntry s).pc = base + 160#64 ∧ (wrapperUpdateEntry s).status = .Running := by
  have argsLive := (nextArguments_control (wrapperInitialized s)).1.2.trans live
  obtain ⟨_, args⟩ := fragment_replay wrapperArgs_decodes.2.1 pc code argsLive
  have forms := localLinked (checkStraightLine_permitted wrapperArgs_decodes.2.1)
  obtain ⟨branch, linked⟩ := wrapperCall_replays .update base (wrapperUpdateSite s) (updatePC pc)
    (args.keeps_code (checkStraightLine_permitted wrapperArgs_decodes.2.1) code) argsLive
  have branchForms : [WrapperCall.update.branch].all linkedInstruction = true := by decide +kernel
  exact ⟨(LinkedPath.from args forms).trans (LinkedPath.from branch branchForms), linked.entry,
    linked.status.trans argsLive⟩

private theorem initLink {windows : Bool} {base : Word} {s : Arm64.State}
    (a : CallerSHAInitStage windows base s) :
    (callerSHAInitState windows s).readReg64 .lr = base + 832#64 + expandHashOffset windows + 48#64 := by
  have shape (t : Arm64.State) :
      (wrapperInitEntry t).readReg64 .lr = (wrapperInitEntry t).pc - 64#64 := by
    have any (u : Arm64.State) :
        (wrapperCallee .init u).readReg64 .lr = (wrapperCallee .init u).pc - 64#64 := by
      change u.pc + 4#64 = u.pc + 68#64 - 64#64
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    exact any (wrapperInitSite t)
  rw [shape, a.initPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem publicKey_shaUpdateEntry {windows : Bool} {base : Word} {s : Arm64.State}
    (stage : CallerSHAInitStage windows base s)
    (wrapperText : (seedWrapperProgram (base + 832#64 + expandHashOffset windows)).CodeLoaded s.mem)
    (updateText : (SeedRoutine.update.image (base + 832#64 + expandHashOffset windows + 160#64)).CodeLoaded s.mem) :
    LinkedPath s (callerSHAUpdateState windows s) ∧
    (SeedRoutine.update.image (base + 832#64 + expandHashOffset windows + 160#64)).CodeLoaded
      (callerSHAUpdateState windows s).mem ∧
    (callerSHAUpdateState windows s).pc = base + 832#64 + expandHashOffset windows + 160#64 ∧
    (callerSHAUpdateState windows s).status = .Running := by
  let sha := callerSHAState windows s
  let init := callerSHAInitState windows s
  let wb := base + 832#64 + expandHashOffset windows
  obtain ⟨_, replay⟩ := seedInit_replays (wb + 112#64) init stage.initOperands stage.initPC stage.initText stage.initLive
  have linked := LinkedPath.from replay (localLinked seedInit_localForms)
  have initPath : LinkedPath s (wrapperInitialized sha) := stage.initPath.trans linked
  have control := Crypto.SHA512.ARM64.arm_effect init stage.initOperands
  have backPC : (wrapperInitialized sha).pc = wb + 48#64 := control.2.2.1.trans (initLink stage)
  have alive : (wrapperInitialized sha).status = .Running := control.2.2.2.2.trans stage.initLive
  obtain ⟨es, first⟩ := initPath
  obtain ⟨next, pc, running⟩ := updatePathFromInit (first.keepsCode wrapperText) backPC alive
  have full := (show LinkedPath s (wrapperInitialized sha) from ⟨es, first⟩).trans next
  obtain ⟨events, native⟩ := full
  exact ⟨⟨events, native⟩, native.keepsCode updateText, pc, running⟩

private theorem wrapperUpdate_dataFromInit (s : Arm64.State)
    (frame : SeedFrameGrants s) (init : Crypto.SHA512.ARM64.Operands (wrapperInitEntry s))
    (descriptor : s.readReg64 .x0 = s.sp) :
    (wrapperUpdateEntry s).mem.read64 ((wrapperUpdateEntry s).sp + 64#64) = 0#64 ∧
    ∀ i : Fin 3, (wrapperUpdateEntry s).mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) := by
  have desc := wrapperDescriptor_afterInit s frame init descriptor
  have stack := desc.1.trans (wrapperLocalStack s frame).symm
  refine ⟨?_, ?_⟩
  · rw [stack, updateMem]
    exact initializedCount s init
  · intro i
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact desc.2.2 ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

private theorem stackAt {root : Word} {s : Arm64.State} (a : PointStackGrants root s)
    (down off : Nat) (depth : down ≤ 1504) (fits : off + 8 ≤ down) :
    s.mem.canRead (root - BitVec.ofNat 64 down + BitVec.ofNat 64 off) 8 = true ∧
    s.mem.canWrite (root - BitVec.ofNat 64 down + BitVec.ofNat 64 off) 8 = true := by
  let index := 1504 - down
  rw [inStack root down index (by omega)]
  have ready := a (index + off) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at ready
  exact ready

private theorem updateSaved_rights (s : Arm64.State) (a : SeedFrameGrants s)
    (p : Word) (grant : s.mem.canRead p 8 = true ∧ s.mem.canWrite p 8 = true) :
    (updateSaved s).mem.canRead p 8 = true ∧ (updateSaved s).mem.canWrite p 8 = true := by
  have m : (updateSaved s).mem = Crypto.HMACSHA256.ARM64.frameMem s 96#64 :=
    (seedFrame_enter .update s a).memory
  rw [m]
  exact ⟨Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ grant.1,
    (Crypto.HMACSHA256.ARM64.writeWords_canWrite _ _ _ _ _ _).trans grant.2⟩

private theorem updateSaved_word (s : Arm64.State) (a : SeedFrameGrants s) (off : Nat) (fits : off ≤ 512) :
    (updateSaved s).mem.read64 (s.sp + BitVec.ofNat 64 off) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 off) :=
  seedFrame_keepsWordAbove .update s a off fits

private theorem restoreDescriptorOffset {root sp : Word}
    (p : root - 448#64 = sp + 304#64) (off : Nat) :
    root - 448#64 + BitVec.ofNat 64 off = sp + BitVec.ofNat 64 (304 + off) := by
  rw [p, BitVec.ofNat_add, ← BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem publicKey_shaUpdateStage {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (stage : CallerSHAInitStage windows base s)
    (wrapperText : (seedWrapperProgram (base + 832#64 + expandHashOffset windows)).CodeLoaded s.mem)
    (updateText : (SeedRoutine.update.image (base + 832#64 + expandHashOffset windows + 160#64)).CodeLoaded s.mem) :
    CallerSHAUpdateStage windows base s := by
  let sha := callerSHAState windows s
  let up := callerSHAUpdateState windows s
  obtain ⟨path, text, pc, alive⟩ := publicKey_shaUpdateEntry stage wrapperText updateText
  have desc := wrapperDescriptor_afterInit sha stage.wrapperFrame stage.initOperands stage.descriptor
  have stack : up.sp = s.sp - 752#64 := by
    rw [show up.sp = _ from desc.1, stage.wrapperStack, BitVec.sub_sub]
    rfl
  have perms := (initStackRights call).transport path
  have frame := (snapshotFrame_fromStack 752 call.available (beq_iff_eq.mp call.aligned)
    (by decide) (by decide) stack perms).1
  have prologue : SeedFrameGrants up := ⟨frame.aligned, frame.frameAligned, frame.write⟩
  have saved := seedFrame_enter .update up prologue
  have countPtr : (updateSaved up).readReg64 .x0 = up.sp := saved.first.trans (contextUpdate sha)
  have descPtr : (updateSaved up).readReg64 .x1 = s.sp - 448#64 := saved.second.trans (desc.2.1.trans stage.wrapperStack)
  have count := wrapperUpdate_dataFromInit sha stage.wrapperFrame stage.initOperands stage.descriptor
  have word atOff (w : Fin 3) (which : atOff = 8 * w.val) :
      (updateSaved up).mem.read64 (s.sp - 448#64 + BitVec.ofNat 64 atOff) =
        sha.mem.read64 (sha.sp + BitVec.ofNat 64 atOff) := by
    have eq : s.sp - 448#64 + BitVec.ofNat 64 atOff = up.sp + BitVec.ofNat 64 (304 + atOff) := by
      apply restoreDescriptorOffset
      rw [stack, show 752#64 = 448#64 + 304#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    have bound : 304 + atOff ≤ 512 := by have := w.isLt; omega
    rw [eq, updateSaved_word up prologue _ bound, ← eq, ← stage.wrapperStack, which]
    exact count.2 w
  have writableCount : (updateSaved up).mem.canRead (up.sp + 64#64) 8 = true ∧
      (updateSaved up).mem.canWrite (up.sp + 64#64) 8 = true := by
    apply updateSaved_rights up prologue
    rw [stack]
    exact stackAt perms 752 64 (by decide) (by decide)
  have readOff : (updateSaved up).mem.canRead (s.sp - 448#64 + 8#64) 8 = true :=
    (updateSaved_rights up prologue _ (stackAt perms 448 8 (by decide) (by decide))).1
  have readLen : (updateSaved up).mem.canRead (s.sp - 448#64 + 16#64) 8 = true :=
    (updateSaved_rights up prologue _ (stackAt perms 448 16 (by decide) (by decide))).1
  refine ⟨path, text, pc, alive, stack, prologue, countPtr.trans stack, descPtr, ?_, ?_⟩
  · exact ⟨descPtr.symm ▸ readOff, descPtr.symm ▸ readLen, countPtr.symm ▸ writableCount.1,
      countPtr.symm ▸ writableCount.2,
      descPtr.symm ▸ ((word 16 ⟨2, by decide⟩ rfl).trans stage.descriptorLength),
      countPtr.symm ▸ ((updateSaved_word up prologue 64 (by decide)).trans count.1)⟩
  · rw [descPtr]
    exact (word 8 ⟨1, by decide⟩ rfl).trans stage.descriptorOffset

end Crypto.Ed25519.PublicKey.ARM64
