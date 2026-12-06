import Proofs.SHA512OneShot.ARM64Caller
import Proofs.Ed25519PublicKey.ARM64CallerSHAInit

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PublicKey.ARM64 (subAligned wrapperLocalStack LinkedPath LinkedReplay linkedInstruction)
open Crypto.Keccak256 (CallMemory)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

private theorem frameAddress (s : Arm64.State) (n : Nat) (fits : n ≤ 1040) :
    s.sp - BitVec.ofNat 64 n = s.sp - 1040#64 + BitVec.ofNat 64 (1040 - n) := by
  have h : (1040#64 : Word) = BitVec.ofNat 64 n + BitVec.ofNat 64 (1040 - n) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le fits]
  rw [h, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem wrapperFrame_fromCaller {base : Word} (call : Invocation base) : SeedFrameGrants call.view := by
  refine ⟨call.caller.stackAligned, ?_, ?_⟩
  · exact subAligned call.view.sp 96 (by have := call.caller.stackSpace; exact Nat.le_trans (by decide) this)
      (by decide) (beq_iff_eq.mp call.caller.stackAligned)
  · intro i
    have bound : 944 + 8 * i.val + 8 ≤ 1040 := by have := i.isLt; omega
    change call.view.mem.canWrite (call.view.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [show call.view.sp - 96#64 = call.memory.frame.base + 944#64 from frameAddress call.view 96 (by decide),
      BitVec.add_assoc, ← show BitVec.ofNat 64 944 = 944#64 from rfl, ← BitVec.ofNat_add]
    exact call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h) _ 8 bound

structure CallerInitStages (base : Word) (s : Arm64.State) : Prop where
  frame : SeedFrameGrants s
  path : LinkedPath s (wrapperInitEntry s)
  pc : (wrapperInitEntry s).pc = base + 112#64
  stack : (wrapperInitEntry s).sp = s.sp - 304#64
  status : (wrapperInitEntry s).status = .Running
  text : (seedInitProgram (base + 112#64)).CodeLoaded (wrapperInitEntry s).mem
  operands : Crypto.SHA512.ARM64.Operands (wrapperInitEntry s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem callerInitStages {base : Word} (call : Invocation base) : CallerInitStages base call.view := by
  let s := call.view
  let init := wrapperInitEntry s
  have frame := wrapperFrame_fromCaller call
  have wrapperFits : ∀ a : Word, 0 + (seedWrapperProgram a).code.length ≤ 2256 := by
    intro a
    change 0 + (seedWrapperProgram 0#64).code.length ≤ 2256
    decide +kernel
  have initFits : ∀ a : Word, 112 + (seedInitProgram a).code.length ≤ 2256 := by
    intro a
    change 112 + (seedInitProgram 0#64).code.length ≤ 2256
    decide +kernel
  have code := call.codeSlice (seedWrapperProgram base) 0 (by change base = base + 0#64; simp)
    (wrapperFits _) call.caller.image.wrapper
  have initCode := call.codeSlice (seedInitProgram (base + 112#64)) 112 rfl
    (initFits _) call.caller.image.init
  obtain ⟨front, pc, alive⟩ := wrapperStart_replays base s frame call.caller.entry code call.caller.running
  obtain ⟨callInit, view⟩ := wrapperCall_replays .init base (wrapperInitSite s) pc (front.keepCode code) alive
  obtain ⟨instructions, _, straight, approved⟩ := front
  have legal : instructions.all linkedInstruction = true := by
    apply List.all_eq_true.mpr
    intro i h
    simp [linkedInstruction, List.all_eq_true.mp approved i h]
  obtain ⟨es, replay⟩ := (LinkedPath.from straight legal).trans
    (LinkedPath.from callInit (by decide +kernel))
  have sp := wrapperLocalStack s frame
  have address : Crypto.SHA512.ARM64.buffer init = call.memory.frame.base + 736#64 := by
    change init.readReg64 .x0 = _
    rw [show init.readReg64 .x0 = init.sp from initContext s, show init.sp = _ from sp]
    exact frameAddress s 304 (by decide)
  have pool : Crypto.SHA512.ARM64.pool init = base + 2192#64 := by
    unfold Crypto.SHA512.ARM64.pool
    rw [show init.pc = base + 112#64 from view.entry, BitVec.add_assoc]
    rfl
  refine ⟨frame, ⟨es, replay⟩, view.entry, sp, view.status.trans alive, replay.keepsCode initCode, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [pool, BitVec.add_assoc, ← show BitVec.ofNat 64 2192 = 2192#64 from rfl, ← BitVec.ofNat_add]
    exact replay.keepsReadable _ 8 (call.spanRead _ call.caller.memory.imageValid
      (fun _ h => .inr (.inr (.inr h))) _ 8 (by change 2192 + 8 * i + 8 ≤ 2256; omega))
  · intro i hi
    rw [address, BitVec.add_assoc, ← show BitVec.ofNat 64 736 = 736#64 from rfl, ← BitVec.ofNat_add]
    exact replay.keepsWritable _ 8 (call.spanWrite _ call.caller.memory.frameValid
      (fun _ h => .inr h) _ 8 (by change 736 + 8 * i + 8 ≤ 1040; omega))
  · intro i hi j
    rw [pool, address, BitVec.add_assoc (base + 2192#64), ← BitVec.ofNat_add]
    let p := base + 2192#64 + BitVec.ofNat 64 (8 * i + j.val)
    have member : call.memory.image.Contains p := by
      unfold p
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2192 = 2192#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.caller.memory.imageValid _ (by
        change 2192 + (8 * i + j.val) < 2256
        have := j.isLt
        omega)
    let buffer := regionSlice call.memory.frame 736 72
    have fit : 736 + 72 ≤ call.memory.frame.bytes := by change 736 + 72 ≤ 1040; decide
    exact caller_outside_delta buffer (Crypto.HMACSHA256.regionSlice_valid _ 736 72 call.caller.memory.frameValid fit) p
      (fun inside => call.caller.memory.frameImage p
        ⟨regionSlice_inside _ 736 72 call.caller.memory.frameValid fit p inside, member⟩)

end Crypto.SHA512OneShot.ARM64
