import Proofs.SHA512OneShot.RISCV64UpdateFromCaller
import Proofs.SHA512OneShot.RISCV64WrapperFinal
import Proofs.SHA512OneShot.RISCV64UpdateFrame
import Proofs.SHA512OneShot.RISCV64PaddingWords

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute savedBase reservedStack caller_enter_execution)
open Crypto.SHA512Block.RISCV64 (SeedInitInput seedWrapperInitEntry seedWrapperInitReturn seedWrapperEntered seedWrapperUpdateEntry seedWrapperContext
  seedWrapperFinal_effect seedWrapperInit_effect seedInitCall_result seedWrapperUpdate_effect seedUpdateCheckBlocks seedUpdateEntered seedUpdateBeforeBlocks seedFinalizeEntered seedFinalizeEntered_stack
  wrapperUpdateEntry_view contextCount contextBuffer seedBuffer localBase outsideFrame wordOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Block roundConstant)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock messageBlocks)

def Invocation.floor {base : Addr} (call : Invocation base) : Addr := call.view.reg 2#5 - 1184#64

private theorem wrapperContext_eq (s : CPU) :
    seedWrapperContext s = (s.reg 2#5 - 1184#64) + BitVec.ofNat 64 864 := by
  change s.reg 2#5 - 320#64 = s.reg 2#5 - 1184#64 + 864#64
  rw [show 1184#64 = 320#64 + 864#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem wrapperInnerSave_eq (s : CPU) :
    seedWrapperContext s - 112#64 = (s.reg 2#5 - 1184#64) + BitVec.ofNat 64 752 := by
  change s.reg 2#5 - 320#64 - 112#64 = s.reg 2#5 - 1184#64 + 752#64
  rw [BitVec.sub_sub, show 320#64 + 112#64 = 432#64 from rfl,
    show 1184#64 = 432#64 + 752#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem updateOutsideFromCaller {base : Addr} (call : Invocation base) (p : Addr)
    (outside : 1064 ≤ (p - call.floor).toNat) :
    OutsideUpdate (seedWrapperUpdateEntry call.view) call.message p := by
  let s := call.view
  let update := seedWrapperUpdateEntry s
  let entry := seedUpdateEntered update
  let data := seedUpdateBeforeBlocks entry
  let c := fullCall data
  have init := callerInit call
  have view := wrapperUpdateEntry_view s init
  have initHash := wrapperUpdate_initial s init
  have buffer : entry.reg 10#5 = call.floor + BitVec.ofNat 64 864 := view.ctx.trans (wrapperContext_eq s)
  have count : contextCount entry = call.floor + BitVec.ofNat 64 928 := by
    rw [contextCount, buffer, BitVec.add_assoc]
    rfl
  have tail : contextBuffer entry = call.floor + BitVec.ofNat 64 936 := by
    rw [contextBuffer, buffer, BitVec.add_assoc]
    rfl
  have frame : savedBase update = call.floor + BitVec.ofNat 64 752 := by
    rw [← updateEntered_stack update, show entry.reg 2#5 = _ from view.sp]
    exact wrapperInnerSave_eq s
  have activity := emptyUpdate_effect entry (entry.mem.read64 (entry.reg 11#5 + 16#64)) initHash.1 rfl
  have gate := fullBlockGate_effect data
  have route := updateFullCall_effect (execute seedUpdateCheckBlocks data)
  have localFrame : localBase c = call.floor := by
    have initial : data.reg 2#5 = seedWrapperContext s - 112#64 := activity.stack.trans view.sp
    have during : (execute seedUpdateCheckBlocks data).reg 2#5 = seedWrapperContext s - 112#64 := gate.stack.trans initial
    have sp : c.reg 2#5 = seedWrapperContext s - 112#64 := route.stack.trans during
    rw [localBase, reservedStack, sp]
    change s.reg 2#5 - 320#64 - 112#64 - 752#64 = s.reg 2#5 - 1184#64
    simp [BitVec.sub_sub]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show savedBase (seedWrapperUpdateEntry call.view) = _ from frame]
    exact frameOffset _ _ 752 1064 104 (by decide) (by decide) outside
  · intro _
    rw [outsideFrame, show localBase _ = _ from localFrame]
    exact (by decide : 752 ≤ 1064).trans outside
  · rw [show entry.reg 10#5 = _ from buffer]
    exact frameOffset _ _ 864 1064 64 (by decide) (by decide) outside
  · rw [show contextCount entry = _ from count]
    exact frameOffset _ _ 928 1064 8 (by decide) (by decide) outside
  · rw [show contextBuffer entry = _ from tail]
    exact frameOffset _ _ 936 1064 _ (by decide) (by have := Nat.mod_lt call.message.bytes.size (by decide : 0 < 128); omega) outside

def Invocation.finalState {base : Addr} (call : Invocation base) := wrapperFinalEntry call.view call.message
def Invocation.finalEntered {base : Addr} (call : Invocation base) := seedFinalizeEntered call.finalState

set_option maxRecDepth 8192 in
private theorem caller_update_link (s : CPU) (init : SeedInitInput (seedWrapperInitEntry s)) :
    (seedWrapperUpdateEntry s).reg 1#5 = s.pc + 46#64 := by
  have pass := seedWrapperInit_effect (seedWrapperEntered s)
  have boot := seedInitCall_result (seedWrapperInitEntry s) init
  have route := seedWrapperUpdate_effect (seedWrapperInitReturn s)
  have a : (seedWrapperUpdateEntry s).reg 1#5 = (seedWrapperInitReturn s).pc + 8#64 := route.1.ra
  have b : (seedWrapperInitReturn s).pc = (seedWrapperInitEntry s).reg 1#5 := boot.returns
  have c : (seedWrapperInitEntry s).reg 1#5 = (seedWrapperEntered s).pc + 10#64 := pass.1.ra
  have d : (seedWrapperEntered s).pc = s.pc + 28#64 := (caller_enter_execution s 208).2.1
  rw [a, b, c, d, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem finalEnterOutsideCall (s : CPU) (p : Addr) (apart : 104 ≤ (p - savedBase s).toNat) :
    (seedFinalizeEntered s).mem.cells p = s.mem.cells p := by
  rw [seedFinalizeEntered, (caller_enter_execution s 0).2.2]
  exact writeWords_outside _ _ _ 13 p apart

structure FinalEntryGeometry {base : Addr} (call : Invocation base) : Prop where
  context : call.finalEntered.reg 10#5 = call.floor + BitVec.ofNat 64 864
  buffer : seedBuffer call.finalEntered = call.floor + BitVec.ofNat 64 936
  sp : call.finalEntered.reg 2#5 = call.floor + BitVec.ofNat 64 752
  saved : savedBase call.finalState = call.floor + BitVec.ofNat 64 752
  output : call.finalEntered.reg 11#5 = call.view.reg 11#5
  pc : call.finalEntered.pc = base + 412#64
  link : call.finalState.reg 1#5 = base + 54#64
  data : WrapperFinalData call.view call.finalEntered call.message
  outside : ∀ p : Addr, 1184 ≤ (p - call.floor).toNat →
    call.finalEntered.mem.cells p = call.view.mem.cells p

attribute [local irreducible] wrapperFinalEntry seedFinalizeEntered wrapperUpdateOut messageUpdate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem finalEntryGeometry {base : Addr} (call : Invocation base) : FinalEntryGeometry call := by
  let s := call.view
  let update := seedWrapperUpdateEntry s
  let entry := seedUpdateEntered update
  let staged := wrapperUpdateOut s call.message
  let before := wrapperFinalEntry s call.message
  let after := seedFinalizeEntered before
  have init := callerInit call
  have parameter := updateFromCaller call
  have reference : UpdateReferenceResult update staged call.message := by
    unfold staged wrapperUpdateOut
    exact messageUpdate_reference update call.message parameter
  have arriving := wrapperFinal_data s call.message init reference
  have args := seedWrapperFinal_effect staged
  have view := wrapperUpdateEntry_view s init
  have outerStack : update.reg 2#5 = seedWrapperContext s := by
    have saved := (updateEntered_stack update).symm.trans view.sp
    change update.reg 2#5 - 112#64 = seedWrapperContext s - 112#64 at saved
    simpa only [BitVec.sub_add_cancel] using congrArg (· + 112#64) saved
  have finalStack : before.reg 2#5 = seedWrapperContext s := by
    unfold before wrapperFinalEntry
    exact args.1.sp.trans (reference.abi.stack.trans outerStack)
  have stack : savedBase before = call.floor + BitVec.ofNat 64 752 := by
    rw [savedBase, finalStack]
    exact wrapperInnerSave_eq s
  have finalCtx : after.reg 10#5 = call.floor + BitVec.ofNat 64 864 := arriving.ctx.trans (wrapperContext_eq s)
  have buffer : seedBuffer after = call.floor + BitVec.ofNat 64 936 := by
    rw [seedBuffer, finalCtx, BitVec.add_assoc]
    rfl
  have updateLink : update.reg 1#5 = base + 46#64 :=
    (caller_update_link s init).trans (congrArg (· + 46#64) call.caller.pc)
  have updatePC : staged.pc = base + 46#64 := reference.abi.returns.trans updateLink
  have finalPC : before.pc = base + 384#64 := by
    unfold before wrapperFinalEntry
    rw [args.1.pc, updatePC, BitVec.add_assoc]
    rfl
  refine ⟨finalCtx, buffer, (seedFinalizeEntered_stack before).trans stack, stack, arriving.dst, ?_, ?_, arriving, ?_⟩
  · change (seedFinalizeEntered before).pc = _
    rw [seedFinalizeEntered, (caller_enter_execution before 0).2.1, finalPC, BitVec.add_assoc]
    rfl
  · unfold Invocation.finalState
    unfold wrapperFinalEntry
    rw [args.1.ra, updatePC, BitVec.add_assoc]
    rfl
  · intro p outside
    have saveApart : 104 ≤ (p - savedBase before).toNat := by
      rw [stack]
      exact frameOffset _ _ 752 1184 104 (by decide) (by decide) outside
    have enter : after.mem.cells p = before.mem.cells p := finalEnterOutsideCall before p saveApart
    have saved : staged.mem.cells p = update.mem.cells p := by
      unfold staged wrapperUpdateOut
      exact messageUpdate_outside update call.message parameter p
        (updateOutsideFromCaller call p ((by decide : 1064 ≤ 1184).trans outside))
    have prevOutside : 1184 ≤ (p - (s.reg 2#5 - 1184#64)).toNat := outside
    have previous := wrapperUpdate_outside s init p prevOutside
    have savedNone : (seedUpdateEntered update).mem.cells p = update.mem.cells p := by
      have o := updateOutsideFromCaller call p ((by decide : 1064 ≤ 1184).trans outside)
      rw [seedUpdateEntered, (caller_enter_execution update 0).2.2]
      exact writeWords_outside _ _ _ 13 p o.saved
    have transfer : before.mem.cells p = staged.mem.cells p := by
      unfold before wrapperFinalEntry
      exact congrArg (fun m => m.cells p) args.1.mem
    unfold Invocation.finalEntered Invocation.finalState
    have left : after.mem.cells p = staged.mem.cells p := enter.trans transfer
    have center : staged.mem.cells p = (seedUpdateEntered update).mem.cells p := saved.trans savedNone.symm
    have right : staged.mem.cells p = s.mem.cells p := by
      rw [center]
      unfold update
      exact previous
    exact left.trans right

end Crypto.SHA512OneShot.RISCV64
