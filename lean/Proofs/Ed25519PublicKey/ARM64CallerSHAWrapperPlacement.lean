import Proofs.Ed25519PublicKey.ARM64CallerSHAFinalReturn
import Proofs.SHA512Block.ARM64SeedUpdateOutside

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private theorem wrapperSlotDistance (root : Word) (off : Fin 96) (down : Nat) (extent : down ≤ 1504) :
    (root - 544#64 + BitVec.ofNat 64 off.val - (root - BitVec.ofNat 64 down)).toNat =
      (2^64 - (1504 - down) + (960 + off.val)) % 2^64 := by
  rw [inStack root 544 960 (by decide), inStack root down (1504 - down) (by omega),
    BitVec.add_assoc, ← show BitVec.ofNat 64 960 = 960#64 from rfl, ← BitVec.ofNat_add,
    shifted_delta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := off.isLt; omega : 960 + off.val < 2^64),
    Nat.mod_eq_of_lt (by omega : 1504 - down < 2^64)]

private theorem wrapperSlotDistance_fixed (root : Word) (off : Fin 96) :
    let p := root - 544#64 + BitVec.ofNat 64 off.val
    72 ≤ (p - (root - 752#64)).toNat ∧
    96 ≤ (p - (root - 848#64)).toNat ∧
    640 ≤ (p - (root - 1488#64)).toNat ∧
    8 ≤ (p - (root - 688#64)).toNat ∧
    128 ≤ (p - (root - 680#64)).toNat ∧
    64 ≤ (p - (root - 288#64)).toNat := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wrapperSlotDistance root off 752 (by decide)]
    rw [show 2^64 - (1504 - 752) + (960 + off.val) = 2^64 + (208 + off.val) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega
  · rw [wrapperSlotDistance root off 848 (by decide)]
    rw [show 2^64 - (1504 - 848) + (960 + off.val) = 2^64 + (304 + off.val) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega
  · rw [wrapperSlotDistance root off 1488 (by decide)]
    rw [show 2^64 - (1504 - 1488) + (960 + off.val) = 2^64 + (944 + off.val) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega
  · rw [wrapperSlotDistance root off 688 (by decide)]
    rw [show 2^64 - (1504 - 688) + (960 + off.val) = 2^64 + (144 + off.val) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega
  · rw [wrapperSlotDistance root off 680 (by decide)]
    rw [show 2^64 - (1504 - 680) + (960 + off.val) = 2^64 + (136 + off.val) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega
  · rw [wrapperSlotDistance root off 288 (by decide), Nat.mod_eq_of_lt (by have := off.isLt; omega)]
    omega

private theorem statusShape (s : Arm64.State) :
    let out := runDecoded seedStatusZero s
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := ⟨rfl, rfl, rfl⟩

private theorem wrapperReturningShape (s : Arm64.State) :
    (wrapperReturning s).mem = (wrapperFinalized s).mem ∧
    (wrapperReturning s).sp = (wrapperFinalized s).sp ∧
    (wrapperReturning s).status = (wrapperFinalized s).status := statusShape (wrapperFinalized s)

private theorem nestedSaveAddress (root q : Word) (h : q = root - 752#64) :
    q - 96#64 = root - 848#64 := by
  rw [h, BitVec.sub_sub]
  rfl

private theorem nestedBufferAddress (root q : Word) (h : q = root - 752#64) :
    q + 72#64 = root - 680#64 := by
  rw [h, show 752#64 = 680#64 + 72#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem wrapperInitKeepsSlots (root : Word) (sha : Arm64.State)
    (frameGrant : SeedFrameGrants sha) (initGrant : Crypto.SHA512.ARM64.Operands (wrapperInitEntry sha))
    (shaStack : sha.sp = root - 448#64) (off : Fin 96) :
    (wrapperUpdateEntry sha).mem.cells (root - 544#64 + BitVec.ofNat 64 off.val) =
      (frameMem sha 96#64).cells (root - 544#64 + BitVec.ofNat 64 off.val) := by
  let p := root - 544#64 + BitVec.ofNat 64 off.val
  have shaLocals : sha.sp - 304#64 = root - 752#64 := by
    rw [shaStack, BitVec.sub_sub]
    rfl
  have outside : 72 ≤ (p - (sha.sp - 304#64)).toNat :=
    shaLocals.symm ▸ (wrapperSlotDistance_fixed root off).1
  have initial := wrapperPrefix_afterSave sha frameGrant initGrant p outside
  have frame := (seedFrame_enter .wrapper sha frameGrant).memory
  exact initial.2.trans (congrArg (fun m : Arm64.Memory => m.cells p) frame)

private theorem wrapperUpdateKeepsSlots (root : Word) (up : Arm64.State)
    (place : SeedUpdatePlacement up) (sp : up.sp = root - 752#64)
    (ctx : up.readReg64 .x0 = root - 752#64) (off : Fin 96) :
    (updateReturned up).mem.cells (root - 544#64 + BitVec.ofNat 64 off.val) =
      up.mem.cells (root - 544#64 + BitVec.ofNat 64 off.val) := by
  let p := root - 544#64 + BitVec.ofNat 64 off.val
  have distance := wrapperSlotDistance_fixed root off
  have count : up.readReg64 .x0 + 64#64 = root - 688#64 := by
    rw [ctx, show 752#64 = 688#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  exact seedUpdate_keepsOutside up place p ((nestedSaveAddress root _ sp).symm ▸ distance.2.1)
    (count.symm ▸ distance.2.2.2.1)
    ((nestedBufferAddress root _ ctx).symm ▸ ((by decide : 32 ≤ 128).trans distance.2.2.2.2.1))

private theorem wrapperFinalKeepsSlots {base : Word} (root : Word) (fin : Arm64.State)
    (place : SeedFinalPlacement base fin) (sp : fin.sp = root - 752#64)
    (ctx : fin.readReg64 .x0 = root - 752#64) (out : fin.readReg64 .x1 = root - 288#64)
    (off : Fin 96) :
    (seedFinalReturned fin).mem.cells (root - 544#64 + BitVec.ofNat 64 off.val) =
      fin.mem.cells (root - 544#64 + BitVec.ofNat 64 off.val) := by
  let p := root - 544#64 + BitVec.ofNat 64 off.val
  have distance := wrapperSlotDistance_fixed root off
  have deepest : fin.sp - 96#64 - 640#64 = root - 1488#64 := by
    rw [nestedSaveAddress root _ sp, BitVec.sub_sub]
    rfl
  exact seedFinal_keepsOutside place p ((nestedSaveAddress root _ sp).symm ▸ distance.2.1)
    (deepest.symm ▸ distance.2.2.1) (ctx.symm ▸ ((by decide : 64 ≤ 72).trans distance.1))
    ((nestedBufferAddress root _ ctx).symm ▸ distance.2.2.2.2.1) (out.symm ▸ distance.2.2.2.2.2)

private theorem wrapperFinalizedShape (sha : Arm64.State) :
    wrapperFinalized sha = seedFinalReturned (wrapperFinalEntry sha) := rfl

set_option maxRecDepth 8192 in
private theorem wrapperSavedBytes {base : Word} (root : Word) (sha : Arm64.State)
    (frameGrant : SeedFrameGrants sha) (initGrant : Crypto.SHA512.ARM64.Operands (wrapperInitEntry sha))
    (placeUpdate : SeedUpdatePlacement (wrapperUpdateEntry sha))
    (placeFinal : SeedFinalPlacement base (wrapperFinalEntry sha))
    (shaStack : sha.sp = root - 448#64)
    (updateStack : (wrapperUpdateEntry sha).sp = root - 752#64)
    (finalStack : (wrapperFinalEntry sha).sp = root - 752#64)
    (finalContext : (wrapperFinalEntry sha).readReg64 .x0 = root - 752#64)
    (finalOutput : (wrapperFinalEntry sha).readReg64 .x1 = root - 288#64)
    (off : Fin 96) :
    (wrapperFinalized sha).mem.cells (root - 544#64 + BitVec.ofNat 64 off.val) =
      (frameMem sha 96#64).cells (root - 544#64 + BitVec.ofNat 64 off.val) := by
  let p := root - 544#64 + BitVec.ofNat 64 off.val
  have finalShape := congrArg (fun t : Arm64.State => t.mem.cells p) (wrapperFinalizedShape sha)
  have finish := wrapperFinalKeepsSlots root _ placeFinal finalStack finalContext finalOutput off
  have entryMemory := congrArg (fun m : Arm64.Memory => m.cells p) (contextFinal sha).2.2
  have update := wrapperUpdateKeepsSlots root _ placeUpdate updateStack ((contextUpdate sha).trans updateStack) off
  have initial := wrapperInitKeepsSlots root sha frameGrant initGrant shaStack off
  exact finalShape.trans (finish.trans (entryMemory.trans (update.trans initial)))

private theorem wrapperSlotsRoot (root : Word) : root - 448#64 - 96#64 = root - 544#64 := by
  rw [BitVec.sub_sub]
  rfl

set_option maxRecDepth 8192 in
private theorem wrapperSavedCellsAtFrame {base : Word} (root : Word) (sha : Arm64.State)
    (frameGrant : SeedFrameGrants sha) (initGrant : Crypto.SHA512.ARM64.Operands (wrapperInitEntry sha))
    (placeUpdate : SeedUpdatePlacement (wrapperUpdateEntry sha)) (placeFinal : SeedFinalPlacement base (wrapperFinalEntry sha))
    (shaStack : sha.sp = root - 448#64) (updateStack : (wrapperUpdateEntry sha).sp = root - 752#64)
    (finalStack : (wrapperFinalEntry sha).sp = root - 752#64)
    (finalContext : (wrapperFinalEntry sha).readReg64 .x0 = root - 752#64)
    (finalOutput : (wrapperFinalEntry sha).readReg64 .x1 = root - 288#64) :
    ∀ off : Fin 96, (wrapperFinalized sha).mem.cells (sha.sp - 96#64 + BitVec.ofNat 64 off.val) =
      (frameMem sha 96#64).cells (sha.sp - 96#64 + BitVec.ofNat 64 off.val) := by
  have addr : sha.sp - 96#64 = root - 544#64 :=
    (congrArg (fun p : Word => p - 96#64) shaStack).trans (wrapperSlotsRoot root)
  exact keptAtFrame _ _ _ _ addr
    (wrapperSavedBytes root sha frameGrant initGrant placeUpdate placeFinal shaStack updateStack finalStack finalContext finalOutput)

set_option maxRecDepth 8192 in
private theorem wrapperSaveWord {base : Word} (root : Word) (sha : Arm64.State)
    (frameGrant : SeedFrameGrants sha) (initGrant : Crypto.SHA512.ARM64.Operands (wrapperInitEntry sha))
    (placeUpdate : SeedUpdatePlacement (wrapperUpdateEntry sha)) (placeFinal : SeedFinalPlacement base (wrapperFinalEntry sha))
    (shaStack : sha.sp = root - 448#64) (updateStack : (wrapperUpdateEntry sha).sp = root - 752#64)
    (finalStack : (wrapperFinalEntry sha).sp = root - 752#64)
    (finalContext : (wrapperFinalEntry sha).readReg64 .x0 = root - 752#64)
    (finalOutput : (wrapperFinalEntry sha).readReg64 .x1 = root - 288#64) (i : Fin 12) :
    (wrapperFinalized sha).mem.read64 (sha.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      sha.readReg64 (savedRegister i.val) :=
  finalWordFromCells sha _ (wrapperSavedCellsAtFrame root sha frameGrant initGrant placeUpdate placeFinal
    shaStack updateStack finalStack finalContext finalOutput) i

private theorem finalRunning {s out es} (r : LinkedReplay s es out) : out.status = .Running := by
  induction r with
  | nil _ active => exact active
  | step _ _ _ _ _ ih => exact ih

set_option maxRecDepth 8192 in
theorem publicKey_shaWrapperPlacement {windows : Bool} {base : Word} {s : Arm64.State}
    (caller : PublicKeyEntryCall windows base s) (init : CallerSHAInitStage windows base s)
    (update : CallerSHAUpdateStage windows base s) (final : CallerSHAFinalEntry windows base s)
    (placeFinal : SeedFinalPlacement (base + 832#64 + expandHashOffset windows + 384#64) (callerSHAFinalState windows s))
    (wrapperText : (seedWrapperProgram (base + 832#64 + expandHashOffset windows)).CodeLoaded s.mem) :
    WrapperPlacement (base + 832#64 + expandHashOffset windows) (callerSHAState windows s) := by
  let sha := callerSHAState windows s
  let up := callerSHAUpdateState windows s
  let fin := callerSHAFinalState windows s
  let wb := base + 832#64 + expandHashOffset windows
  have placeUpdate := publicKey_shaUpdatePlacement caller update
  obtain ⟨_, initReplay⟩ := seedInit_replays (wb + 112#64) (callerSHAInitState windows s)
    init.initOperands init.initPC init.initText init.initLive
  have initForm : Crypto.SHA512.ARM64Ops.all linkedInstruction = true := by decide +kernel
  have initPath : LinkedPath s (wrapperInitialized sha) := init.initPath.trans (LinkedPath.from initReplay initForm)
  obtain ⟨_, initEnd⟩ := initPath
  have updateReplay := seedUpdate_replays (wb + 160#64) up placeUpdate update.entry update.text update.running
  have updatePath : LinkedPath s (wrapperUpdated sha) := update.path.trans (updateLinked updateReplay)
  obtain ⟨_, updateEnd⟩ := updatePath
  have finalReplay := seedFinal_replays (wb + 384#64) fin placeFinal final.pc final.text final.running
  have finalPath : LinkedPath s (wrapperFinalized sha) := final.path.trans (seedFinalLinked finalReplay)
  obtain ⟨_, finalEnd⟩ := finalPath
  have after := wrapperReturningShape sha
  have frameSP : (wrapperReturning sha).sp = sha.sp - 96#64 - SeedRoutine.wrapper.locals := by
    rw [after.2.1, show (wrapperFinalized sha).sp = _ from finalReplay.abi.stack, final.stack,
      init.wrapperStack, SeedRoutine.locals, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have returns : (wrapperReturning sha).status = sha.status := by
    have live := finalReplay.abi.status.trans final.running
    obtain ⟨_, before⟩ := init.wrapperPath
    exact after.2.2.trans (live.trans (finalRunning before).symm)
  have frameBase : sha.sp - 96#64 = s.sp - 544#64 := by rw [init.wrapperStack, BitVec.sub_sub]; rfl
  have frame : SeedFrameReturn .wrapper sha (wrapperReturning sha) := by
    refine ⟨init.wrapperFrame.bottom, frameSP, ?_, ?_, returns⟩
    · intro i
      rw [after.1, frameBase, inStack s.sp 544 960 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
      apply finalEnd.keepsReadable
      have grant := publicKey_stackGrants windows s caller.available caller.read caller.stable caller.write (960 + 8 * i.val) 8
        (by have := i.isLt; omega)
      cases windows <;> exact grant.1
    · intro i
      have memWord := congrArg (fun m : Arm64.Memory => m.read64 (sha.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))) after.1
      exact memWord.trans (wrapperSaveWord s.sp sha init.wrapperFrame init.initOperands placeUpdate placeFinal init.wrapperStack
        update.stack final.stack final.context final.destination i)
  exact ⟨init.wrapperFrame, init.initOperands, init.initText, initEnd.keepsCode wrapperText,
    placeUpdate, update.text, updateEnd.keepsCode wrapperText, placeFinal, final.text, finalEnd.keepsCode wrapperText, frame⟩

end Crypto.Ed25519.PublicKey.ARM64
