import Proofs.Ed25519PublicKey.ARM64CallerExpandPrefix
import Proofs.Ed25519PublicKey.ARM64CallerEntryTrace
import Proofs.SHA512Block.ARM64SeedWrapperHash

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word initial)
open Crypto.SHA512Block.ARM64

theorem wrapperLocalStack (s : Arm64.State) (grants : SeedFrameGrants s) :
    (wrapperInitEntry s).sp = s.sp - 304#64 := by
  have control (t : Arm64.State) :
      (wrapperCallee .init (runDecoded wrapperInitArgs t)).sp = t.sp := rfl
  have saved := (seedFrame_enter .wrapper s grants).stack
  change (wrapperCallee .init (runDecoded wrapperInitArgs (wrapperSaved s))).sp = _
  rw [control]
  change (runDecoded SeedRoutine.wrapper.save s).sp = _
  rw [saved, BitVec.sub_sub, SeedRoutine.locals]
  rfl

private theorem stackOffset (windows : Bool) (root : Word) (off : Nat) :
    (stackAllocation (armProfile windows) root).base + BitVec.ofNat 64 off =
      root - 1504#64 + BitVec.ofNat 64 off := by cases windows <;> rfl

private theorem ivStackSeparated {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (iv : Word) (held : (literalRegion (armProfile windows) base .initialHash).Contains iv) :
    72 ≤ (iv - (s.sp - 752#64)).toNat := by
  apply Nat.le_of_not_gt
  intro fits
  let off := (iv - (s.sp - 752#64)).toNat
  have addr : iv = (s.sp - 752#64) + BitVec.ofNat 64 off := by
    dsimp only [off]
    rw [BitVec.ofNat_toNat]
    have eq : BitVec.setWidth 64 (iv - (s.sp - 752#64)) = iv - (s.sp - 752#64) := by simp
    rw [eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have bound : 752 + off < (stackAllocation (armProfile windows) s.sp).bytes := by
    cases windows <;> change 752 + off < 1504 <;> omega
  have within := caller_region_contains_offset _ geometry.stackValid (752 + off) bound
  have changeAddr : (stackAllocation (armProfile windows) s.sp).base + BitVec.ofNat 64 (752 + off) = iv := by
    rw [stackOffset, BitVec.ofNat_add, ← BitVec.add_assoc, ← inStack s.sp 752 752 (by decide), ← addr]
  rw [changeAddr] at within
  exact geometry.literalStack .initialHash iv ⟨held, within⟩

abbrev callerSHAState (windows : Bool) (s : Arm64.State) :=
  expandSHAEntry windows (publicKeyExpandEntry s)

abbrev callerSHAInitState (windows : Bool) (s : Arm64.State) :=
  wrapperInitEntry (callerSHAState windows s)

structure CallerSHAInitStage (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  wrapperFrame : SeedFrameGrants (callerSHAState windows s)
  wrapperPath : LinkedPath s (callerSHAState windows s)
  wrapperStack : (callerSHAState windows s).sp = s.sp - 448#64
  descriptor : (callerSHAState windows s).readReg64 .x0 = (callerSHAState windows s).sp
  descriptorOffset : (callerSHAState windows s).mem.read64 ((callerSHAState windows s).sp + 8#64) = 24#64
  descriptorLength : (callerSHAState windows s).mem.read64 ((callerSHAState windows s).sp + 16#64) = 32#64
  initPath : LinkedPath s (callerSHAInitState windows s)
  initText : (seedInitProgram (base + 832#64 + expandHashOffset windows + 112#64)).CodeLoaded (callerSHAInitState windows s).mem
  initPC : (callerSHAInitState windows s).pc = base + 832#64 + expandHashOffset windows + 112#64
  initLive : (callerSHAInitState windows s).status = .Running
  initStack : (callerSHAInitState windows s).sp = s.sp - 752#64
  initOperands : Crypto.SHA512.ARM64.Operands (callerSHAInitState windows s)

theorem initStackRights {windows : Bool} {base : Word} {s : Arm64.State}
    (a : PublicKeyEntryCall windows base s) : PointStackGrants s.sp s := by
  intro off fits
  have rights := publicKey_stackGrants windows s a.available a.read a.stable a.write off 8 fits
  cases windows <;> exact rights

set_option maxRecDepth 8192 in
theorem publicKey_shaInitStage {windows : Bool} {base : Word} {s : Arm64.State} {seed : Vector UInt8 32}
    (call : PublicKeyEntryCall windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : Crypto.HMACSHA256.ARM64.ScopedPermissions (publicKeyScope windows base s) s.mem)
    (calleeText : (expandProgram windows (base + 832#64)).CodeLoaded s.mem)
    (shaText : (seedWrapperProgram (base + 832#64 + expandHashOffset windows)).CodeLoaded s.mem)
    (initText : (seedInitProgram (base + 832#64 + expandHashOffset windows + 112#64)).CodeLoaded s.mem)
    (seedRead : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (seedBytes : CallerSeedLoaded s seed)
    (ivRead : ∀ i < 8, s.mem.canRead (initHashAddress windows base + BitVec.ofNat 64 (8 * i)) 8 = true) :
    CallerSHAInitStage windows base s := by
  let entry := publicKeyExpandEntry s
  let sha := expandSHAEntry windows entry
  let wb := base + 832#64 + expandHashOffset windows
  let init := wrapperInitEntry sha
  have rootAlign : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp call.aligned
  have bottom := subAligned s.sp 96 (by have := call.available; omega) (by decide) rootAlign
  have front := publicKey_linkedEntryEventsFromCaller call.entry call.running call.code call.aligned bottom
    call.available call.read call.stable call.write
  have enter : LinkedPath s entry := ⟨_, front.1⟩
  have expandCode := front.1.keepsCode calleeText
  obtain ⟨desc, _⟩ := publicKey_descriptorPlacementFromEntry enter front.2.1 front.2.2 expandCode geometry
    call.aligned bottom call.read call.stable call.write seedRead scope seedBytes
  have exp := expand_prefixFromEntry desc.frame desc.header desc.payload front.2.1 front.2.2 expandCode
  have rootFrame := publicKeySaved_effect s call.aligned bottom (fun i =>
    (publicKey_savedSlot_grants windows s call.available call.read call.stable call.write i).2)
  have expandStack := (publicKeyExpand_arguments s).2.2.2.1.trans rootFrame.1
  have shaStack : sha.sp = s.sp - 448#64 := by
    rw [show sha.sp = _ from exp.stack, expandStack, BitVec.sub_sub]
    rfl
  have earlier := enter.trans exp.path
  have grants := initStackRights call
  have shaFrame := (snapshotFrame_fromStack 448 call.available rootAlign (by decide) (by decide) shaStack
    (grants.transport earlier)).1
  have wrapperGrants : SeedFrameGrants sha := ⟨shaFrame.aligned, shaFrame.frameAligned, shaFrame.write⟩
  obtain ⟨earlyEvents, early⟩ := earlier
  have earlier : LinkedPath s sha := ⟨earlyEvents, early⟩
  have text := early.keepsCode shaText
  obtain ⟨start, site, alive⟩ := wrapperStart_replays wb sha wrapperGrants exp.entry text exp.running
  obtain ⟨branch, first⟩ := wrapperCall_replays .init wb (wrapperInitSite sha) site (start.keepCode text) alive
  have branchForms : [WrapperCall.init.branch].all linkedInstruction = true := by decide +kernel
  obtain ⟨instructions, _, straight, forms⟩ := start
  have legal : instructions.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i h
    simp [linkedInstruction, List.all_eq_true.mp forms i h]
  have toInit := earlier.trans ((LinkedPath.from straight legal).trans (LinkedPath.from branch branchForms))
  obtain ⟨initEvents, native⟩ := toInit
  have toInit : LinkedPath s init := ⟨initEvents, native⟩
  have stack : init.sp = s.sp - 752#64 := by
    rw [show init.sp = _ from wrapperLocalStack sha wrapperGrants, shaStack, BitVec.sub_sub]
    rfl
  have ctx : Crypto.SHA512.ARM64.buffer init = s.sp - 752#64 := (initContext sha).trans stack
  have pool : Crypto.SHA512.ARM64.pool init = initHashAddress windows base := by
    unfold Crypto.SHA512.ARM64.pool
    rw [show init.pc = _ from first.entry]
    exact initPoolAddress windows base
  have length := expandDescriptorLength windows entry desc.header desc.payload
  rw [exp.descriptor] at length
  refine ⟨wrapperGrants, earlier, shaStack, exp.descriptor, exp.offset, length,
    toInit, native.keepsCode initText, first.entry, first.status.trans alive, stack, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    rw [pool]
    exact native.keepsReadable _ 8 (ivRead i h)
  · intro i h
    rw [ctx, inStack s.sp 752 752 (by decide)]
    have grant := (grants.transport toInit (752 + 8 * i) (by omega)).2
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at grant
    exact grant
  · intro i fits j
    rw [pool, ctx]
    apply ivStackSeparated geometry
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ivLiteralContains geometry _ (by have := j.isLt; omega)

end Crypto.Ed25519.PublicKey.ARM64
