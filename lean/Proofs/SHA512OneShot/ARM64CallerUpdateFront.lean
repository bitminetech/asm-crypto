import Proofs.SHA512OneShot.ARM64CallerUpdate
import Proofs.SHA512OneShot.ARM64UpdateControl
import Proofs.SHA512Block.ARM64SeedFrameAbove

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (SeedRoutine SeedFrameGrants seedFrames_decodes seedFrame_enter updateSaved)
open Crypto.ARM64.Imported (runDecoded read8_of_cell)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay linkedInstruction subAligned)

private theorem stackOffset (s : Arm64.State) (n : Nat) (limit : n ≤ 1040) :
    s.sp - BitVec.ofNat 64 n = s.sp - 1040#64 + BitVec.ofNat 64 (1040 - n) := by
  have total : (1040#64 : Word) = BitVec.ofNat 64 n + BitVec.ofNat 64 (1040 - n) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le limit]
  rw [total, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem updateFrame {base : Word} (call : Invocation base) :
    SeedFrameGrants (Crypto.SHA512Block.ARM64.wrapperUpdateEntry call.view) := by
  let s := call.view
  let up := Crypto.SHA512Block.ARM64.wrapperUpdateEntry s
  have data := callerUpdateStage call
  have capacity : 1040 ≤ s.sp.toNat := call.caller.stackSpace
  have align : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp call.caller.stackAligned
  have sp : up.sp = s.sp - 304#64 := data.stack
  have stack : up.sp - 96#64 = s.sp - 400#64 := by
    rw [sp, BitVec.sub_sub]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (up.sp &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (subAligned s.sp 304 (by omega) (by decide) align)
  · rw [stack]
    exact subAligned s.sp 400 (by omega) (by decide) align
  · intro i
    rw [stack, show s.sp - 400#64 = call.memory.frame.base + 640#64 from stackOffset s 400 (by decide),
      BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
    obtain ⟨_, native⟩ := data.path
    exact native.keepsWritable _ 8 (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h)
      _ 8 (by change 640 + 8 * i.val + 8 ≤ 1040; have := i.isLt; omega))

structure CallerUpdateFront (base : Word) (s : Arm64.State) (m : Crypto.Reference.ByteList) : Prop where
  frame : SeedFrameGrants (Crypto.SHA512Block.ARM64.wrapperUpdateEntry s)
  path : LinkedPath s (updateSaved (Crypto.SHA512Block.ARM64.wrapperUpdateEntry s))
  encoded : EncodedByteList (updateSaved (Crypto.SHA512Block.ARM64.wrapperUpdateEntry s)).mem (s.readReg64 .x0) m
  context : (updateSaved (Crypto.SHA512Block.ARM64.wrapperUpdateEntry s)).readReg64 .x0 = s.sp - 304#64
  descriptor : (updateSaved (Crypto.SHA512Block.ARM64.wrapperUpdateEntry s)).readReg64 .x1 = s.readReg64 .x0
  ready : UpdateFrontGrants (updateSaved (Crypto.SHA512Block.ARM64.wrapperUpdateEntry s)) (BitVec.ofNat 64 m.bytes.size)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem callerUpdateFront {base : Word} (call : Invocation base) : CallerUpdateFront base call.view call.message := by
  let s := call.view
  let up := Crypto.SHA512Block.ARM64.wrapperUpdateEntry s
  let opened := updateSaved up
  let addr := call.memory.input.base
  have stage := callerUpdateStage call
  have frame := updateFrame call
  have save := seedFrame_enter .update up frame
  have pc : up.pc = base + 160#64 + BitVec.ofNat 64 0 := by simpa using stage.pc
  have live : opened.status = .Running := save.status.trans stage.running
  obtain ⟨_, nativeSave⟩ := fragment_replay (seedFrames_decodes .update).1 pc stage.text live
  have permitted := checkStraightLine_permitted (seedFrames_decodes .update).1
  have linked : (SeedRoutine.update.save.all linkedInstruction) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    simp [linkedInstruction, List.all_eq_true.mp permitted i hi]
  obtain ⟨events, native⟩ := stage.path.trans (LinkedPath.from nativeSave linked)
  have ctx : opened.readReg64 .x0 = s.sp - 304#64 := save.first.trans stage.context
  have descriptor : opened.readReg64 .x1 = addr := save.second.trans stage.descriptor
  have encoding := call.encoded.preserved call.caller.memory.layout call.caller.memory.extent call.caller.memory.inputValid
    (fun p h => native.frame_outside_exclusive call.scoped p (by
      rintro (digest | frame)
      · exact call.caller.memory.digestInput p ⟨digest, h⟩
      · exact call.caller.memory.frameInput p ⟨frame, h⟩))
  have count : opened.mem.read64 (s.sp - 304#64 + 64#64) = 0#64 := by
    have known := Crypto.SHA512Block.ARM64.seedFrame_keepsWordAbove .update up frame 64 (by decide)
    have word : opened.mem.read64 (up.sp + 64#64) = up.mem.read64 (up.sp + 64#64) := known
    rw [stage.stack] at word
    exact word.trans stage.count
  have header (off : Nat) (bound : off + 8 ≤ 16) :
      opened.mem.canRead (addr + 8#64 + BitVec.ofNat 64 off) 8 = true :=
    native.keepsReadable _ 8 (call.spanRead _ call.caller.memory.header_valid (fun _ h => .inl h) _ 8
      (by change off + 8 ≤ 16; exact bound))
  have atCount : s.sp - 304#64 + 64#64 = call.memory.frame.base + 800#64 := by
    rw [stackOffset s 304 (by decide), BitVec.add_assoc]
    rfl
  refine ⟨frame, ⟨events, native⟩, encoding, ctx, descriptor, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [descriptor]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using header 0 (by decide)
  · rw [descriptor]
    exact (show ∀ q : Word, q + 8#64 + 8#64 = q + 16#64 by intro q; rw [BitVec.add_assoc]; rfl) addr ▸
      header 8 (by decide)
  · rw [ctx, atCount]
    exact native.keepsReadable _ 8 (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr (.inl h))) 800 8 (by change 800 + 8 ≤ 1040; decide))
  · rw [ctx, atCount]
    exact native.keepsWritable _ 8 (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h)
      800 8 (by change 800 + 8 ≤ 1040; decide))
  · rw [descriptor]
    exact encoding.count
  · rwa [ctx]

end Crypto.SHA512OneShot.ARM64
