import Proofs.Ed25519PublicKey.RISCV64CallerPrune
import Proofs.Ed25519PublicKey.RISCV64CalleeABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private theorem contextOffset (p a b c d : Addr) :
    p + a + b + c - (p + d) = a + b + c - d := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a + b + c = (a + b + c) + p := by ac_rfl
    _ = ((a + b + c - d) + d) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

def wrapperSaveSlotOffset (root : Bool) : Addr := if root then 688#64 else 384#64

set_option maxRecDepth 8192 in
theorem seedWrapper_savesOutside (sha : CPU) (seed : Vector UInt8 32) (input : SeedWrapperCallInputs sha seed)
    (dst : sha.reg 11#5 = seedWrapperContext sha + 496#64) (root : Bool) (i : Fin 13) (j : Fin 8) :
    WrapperOutside sha (seedWrapperContext sha + wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val) := by
  let ctx := seedWrapperContext sha
  let init := seedWrapperInitEntry sha
  let update := seedWrapperUpdateEntry sha
  let final := seedWrapperFinalEntry sha
  let entered := seedFinalizeEntered final
  let p := ctx + wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val
  have shape := seedWrapper_finalGeometry sha input.init input.update input.updateSaved
  have updateView := wrapperUpdateEntry_view sha input.init
  have initCtx : init.reg 10#5 = ctx :=
    (seedWrapperInit_effect (seedWrapperEntered sha)).1.ctx.trans (enter_stack sha 208)
  have updateFrame : savedBase update = ctx + (-112#64) := by
    change reservedStack update 0 = ctx + (-112#64)
    rw [← enter_stack update 0, show (execute (callerEnter 0) update).reg 2#5 = _ from updateView.sp,
      BitVec.sub_eq_add_neg]
  have finalFrame : savedBase final = ctx + (-112#64) := by rw [shape.saved, BitVec.sub_eq_add_neg]
  have compFrame : localBase entered = ctx + (-864#64) := by rw [shape.localStack, BitVec.sub_eq_add_neg]
  have saveBase : savedBase sha = ctx + 208#64 := by
    unfold savedBase ctx seedWrapperContext reservedStack
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have distance (off : Addr) :
      (p - (ctx + off)).toNat = (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - off).toNat := by
    change ((ctx + wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val) - (ctx + off)).toNat = _
    rw [contextOffset]
  have bounds := (show ∀ (root : Bool) (i : Fin 13) (j : Fin 8),
    72 ≤ (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - 0#64).toNat ∧
    104 ≤ (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - (-112#64)).toNat ∧
    8 ≤ (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - 64#64).toNat ∧
    32 ≤ (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat ∧
    752 ≤ (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - (-864#64)).toNat ∧
    128 ≤ (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat ∧
    64 ≤ (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - 0#64).toNat ∧
    64 ≤ (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - 496#64).toNat ∧
    104 ≤ (wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val - 208#64).toNat by
        intro root i j
        cases root <;> revert i j <;> decide +kernel) root i j
  change WrapperOutside sha p
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [show init.reg 10#5 = _ from initCtx, ← BitVec.add_zero ctx, distance]
    exact bounds.1
  · rw [show savedBase update = _ from updateFrame, distance]
    exact bounds.2.1
  · rw [contextCount, show (seedUpdateEntered update).reg 10#5 = ctx from updateView.ctx, distance]
    exact bounds.2.2.1
  · rw [contextBuffer, show (seedUpdateEntered update).reg 10#5 = ctx from updateView.ctx, distance]
    exact bounds.2.2.2.1
  · rw [show savedBase final = _ from finalFrame, distance]
    exact bounds.2.1
  · rw [outsideFrame, show localBase entered = _ from compFrame, distance]
    exact bounds.2.2.2.2.1
  · rw [seedBuffer, show entered.reg 10#5 = ctx from shape.ctx, distance]
    exact bounds.2.2.2.2.2.1
  · rw [show entered.reg 10#5 = ctx from shape.ctx, ← BitVec.add_zero ctx, distance]
    exact bounds.2.2.2.2.2.2.1
  · rw [show entered.reg 11#5 = _ from shape.dest, show sha.reg 11#5 = ctx + 496#64 from dst, distance]
    exact bounds.2.2.2.2.2.2.2.1
  · rw [saveBase, distance]
    exact bounds.2.2.2.2.2.2.2.2

set_option maxRecDepth 8192 in
theorem expandHashEntry_outside (s : CPU) (seed : Vector UInt8 32) (inv : ExpandSeedPlacement s seed) (p : Addr)
    (headerAway : 24 ≤ (p - s.reg 2#5).toNat) (copyAway : 32 ≤ (p - (s.reg 2#5 + 24#64)).toNat) :
    (expandHashEntry s).mem.cells p = s.mem.cells p := by
  let head := expandHeaderRun s
  let copied := expandCopied s
  have init := expandHeader_effect s
  have copy : PointSnapshot head copied 11#5 24 4 := by
    apply snapshot_effect_bounded _ _ (by decide)
    intro i j
    rw [show head.reg 11#5 = _ from init.seed, snapshotBase, show head.reg 2#5 = _ from init.stack]
    exact inv.copySeparate i j
  have call := expandCall_effect copied
  rw [show (expandHashEntry s).mem = _ from call.memory, show copied.mem = _ from copy.memory,
    snapshotBase, show head.reg 2#5 = _ from init.stack]
  exact (writeWords_outside _ _ _ 4 _ copyAway).trans
    (by rw [show head.mem = _ from init.memory]; exact writeWords_outside _ _ _ 3 _ headerAway)

attribute [local irreducible] seedWrapperReturned

private theorem shaWrapperStableSlot (sha : CPU) (seed : Vector UInt8 32)
    (input : SeedWrapperCallInputs sha seed) (dst : sha.reg 11#5 = seedWrapperContext sha + 496#64)
    (root : Bool) (p : Addr) (i : Fin 13) (j : Fin 8)
    (atSlot : p = seedWrapperContext sha + wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val) :
    (seedWrapperReturned sha).mem.cells p = sha.mem.cells p := by
  apply seedWrapper_outside sha seed input p
  rw [atSlot]
  exact seedWrapper_savesOutside sha seed input dst root i j

private theorem expansionSave_pruneApart (root : Bool) (i : Fin 13) (j : Fin 8) (last : Bool) :
    (864#64 + wrapperSaveSlotOffset root) + wordOffset i.val + BitVec.ofNat 64 j.val ≠
      1360#64 + (if last then 31#64 else 0#64) := by
  cases root <;> cases last <;> revert i j <;> decide +kernel

private theorem expansionSave_headerGap (root : Bool) (i : Fin 13) (j : Fin 8) :
    24 ≤ ((864#64 + wrapperSaveSlotOffset root) + wordOffset i.val + BitVec.ofNat 64 j.val - 1184#64).toNat := by
  cases root <;> revert i j <;> decide +kernel

private theorem expansionSave_copyGap (root : Bool) (i : Fin 13) (j : Fin 8) :
    32 ≤ ((864#64 + wrapperSaveSlotOffset root) + wordOffset i.val + BitVec.ofNat 64 j.val - 1208#64).toNat := by
  cases root <;> revert i j <;> decide +kernel

set_option maxRecDepth 8192 in
theorem expansionFrameByte (root : Bool) (expand sha : CPU) (frame base : Addr) (seed : Vector UInt8 32)
    (wrapperInput : SeedWrapperCallInputs sha seed)
    (dst : sha.reg 11#5 = seedWrapperContext sha + 496#64)
    (ctx : seedWrapperContext sha = frame + 864#64)
    (output : (seedWrapperReturned sha).reg 8#5 = frame + 1360#64)
    (saveBase : base = seedWrapperContext sha + wrapperSaveSlotOffset root)
    (savedSP : (expandSave expand).reg 2#5 = frame + 1184#64)
    (hashMem : ∀ p : Addr, 24 ≤ (p - (expandSave expand).reg 2#5).toNat →
      32 ≤ (p - ((expandSave expand).reg 2#5 + 24#64)).toNat →
      sha.mem.cells p = (expandSave expand).mem.cells p)
    (i : Fin 13) (j : Fin 8) :
    let p := base + wordOffset i.val + BitVec.ofNat 64 j.val
    (runPrune (seedWrapperReturned sha)).mem.cells p = (expandSave expand).mem.cells p := by
  let ready := seedWrapperReturned sha
  let p := base + wordOffset i.val + BitVec.ofNat 64 j.val
  have pEq : p = seedWrapperContext sha + wrapperSaveSlotOffset root + wordOffset i.val + BitVec.ofNat 64 j.val := by
    change base + wordOffset i.val + BitVec.ofNat 64 j.val = _
    rw [saveBase]
  have frameAddr : p = frame + (864#64 + wrapperSaveSlotOffset root) + wordOffset i.val + BitVec.ofNat 64 j.val := by
    rw [pEq, ctx, BitVec.add_assoc frame 864#64 (wrapperSaveSlotOffset root)]
  have wrapperStable := shaWrapperStableSlot sha seed wrapperInput dst root p i j pEq
  have apart (last : Bool) : p ≠ frame + 1360#64 + (if last then 31#64 else 0#64) := by
    intro equality
    rw [frameAddr, BitVec.add_assoc frame, BitVec.add_assoc frame, BitVec.add_assoc frame,
      BitVec.add_right_inj] at equality
    exact expansionSave_pruneApart root i j last equality
  have pruned := runPrune_outside ready p (by rw [output]; simpa using apart false)
    (by rw [output]; simpa using apart true)
  have gap : 24 ≤ (p - (expandSave expand).reg 2#5).toNat := by
    rw [frameAddr, savedSP, contextOffset]
    exact expansionSave_headerGap root i j
  have gapCopy : 32 ≤ (p - ((expandSave expand).reg 2#5 + 24#64)).toNat := by
    rw [frameAddr, savedSP, BitVec.add_assoc frame 1184#64 24#64, contextOffset]
    exact expansionSave_copyGap root i j
  have before : sha.mem.cells p = (expandSave expand).mem.cells p :=
    (hashMem p gap gapCopy)
  exact pruned.trans (wrapperStable.trans before)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem publicKeyExpand_abiFromCaller {s : CPU} {seed : Vector UInt8 32} (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (wrapped : CallerSHAWrapper s (expandSeedHashEntry (publicKeyExpandEntry s)) seed) :
    PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s) := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let ready := seedWrapperReturned sha
  let frame := s.reg 2#5 - 1664#64
  have input := publicKeyExpand_seedInput s seed geometry bytes
  have view : ExpandHashEntryView (expandSave expand) sha seed := expandHashEntry_effect _ seed input
  have shaStack : sha.reg 2#5 = frame + 1184#64 := view.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have ctx : seedWrapperContext sha = frame + 864#64 := by
    unfold seedWrapperContext reservedStack
    rw [shaStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have expandOut : expand.reg 10#5 = frame + 1360#64 := by
    rw [show expand.reg 10#5 = _ from (publicKeyExpand_callArgs s).2.1, reservedStack]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have destination : sha.reg 11#5 = frame + 1360#64 :=
    view.dest.trans ((enter_keeps expand 64 10#5 (by decide)).trans expandOut)
  have dst : sha.reg 11#5 = seedWrapperContext sha + 496#64 := by
    rw [destination, ctx, BitVec.add_assoc]
    rfl
  have link : sha.reg 1#5 = expand.pc + 78#64 := by
    rw [view.link, show (expandSave expand).pc = _ from (caller_enter_execution expand 64).2.1, BitVec.add_assoc]
    rfl
  have even : (sha.reg 1#5).toNat % 2 = 0 := by
    rw [link]
    exact forwardEven expand.pc 78 (publicKeyExpandPrefix_fromCaller s call.expand).aligned (by decide)
  have wrapper := seedWrapper_abi sha seed wrapped.input (seedWrapper_savedFromGeometry sha seed wrapped.input dst even)
  have output : ready.reg 8#5 = frame + 1360#64 :=
    (wrapper.2 ⟨1, by decide⟩).trans (view.savedDst.trans ((enter_keeps expand 64 10#5 (by decide)).trans expandOut))
  have stack : ready.reg 2#5 = reservedStack expand 64 := wrapped.result.2.2.trans (view.stack.trans (enter_stack expand 64))
  have saveBase : savedBase expand = seedWrapperContext sha + 384#64 := by
    rw [ctx]
    have locals := expandEntry_frame s
    unfold savedBase
    unfold reservedStack at locals
    have sp : expand.reg 2#5 = frame + 1360#64 := by
      change expand.reg 2#5 - 176#64 = frame + 1184#64 at locals
      have near := BitVec.sub_eq_iff_eq_add.mp locals
      rw [BitVec.add_assoc] at near
      exact near
    rw [sp, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have expandEven : (expand.reg 1#5).toNat % 2 = 0 := by
    have site := (top_expand s).2
    rw [show expand.reg 1#5 = _ from site, show (publicKeySaved s).pc = _ from (caller_enter_execution s 192).2.1,
      BitVec.add_assoc]
    exact forwardEven s.pc 38 call.expand.entry.pcEven (by decide)
  apply expandReturned_abi expand stack
  refine ⟨expandEven, ?_⟩
  intro i
  let address := savedBase expand + wordOffset i.val
  have left : (expandSave expand).mem.read64 address = expand.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register :=
    caller_enter_saved expand 64 i
  rw [← left]
  apply read64_eq_of_cells
  intro j
  have savedSP : (expandSave expand).reg 2#5 = frame + 1184#64 :=
    (enter_stack expand 64).trans (expandEntry_frame s)
  exact expansionFrameByte false expand sha frame (savedBase expand) seed wrapped.input dst ctx output saveBase savedSP
    (expandHashEntry_outside _ seed input) i j

end Crypto.Ed25519.PublicKey.RISCV64
