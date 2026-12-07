import Proofs.SHA512Blocks.ARM64OrdinaryUpdate
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrameCore
import Proofs.Ed25519PublicKey.ARM64LinkedGrantsCore

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (enter_code enteredState frameMem read64_eq_of_cells writeWords_outside)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay)

structure OrdinaryUpdateFront (s : Arm64.State) (m : ByteList) : Prop where
  grants : UpdatePreludeGrants (updateEntry s) (BitVec.ofNat 64 m.bytes.size)
  path : LinkedPath s (updatePushed (updateEntry s))
  encoded : EncodedByteList (updatePushed (updateEntry s)).mem (s.readReg64 .x0) m
  context : (updatePushed (updateEntry s)).readReg64 .x0 = s.sp - 304#64
  descriptor : (updatePushed (updateEntry s)).readReg64 .x1 = s.readReg64 .x0

private structure OpenedUpdate (s : Arm64.State) : Prop where
  aligned : (updateEntry s).spAligned = true
  bottom : ((updateEntry s).sp - 112#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, (updateEntry s).mem.canWrite ((updateEntry s).sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  entered : updatePushed (updateEntry s) = enteredState (updateEntry s) 112#64
  path : LinkedPath s (updatePushed (updateEntry s))

private theorem countAfterSave (up : Arm64.State) (entered : updatePushed up = enteredState up 112#64) :
    (updatePushed up).mem.read64 (up.sp + 64#64) = up.mem.read64 (up.sp + 64#64) := by
  rw [entered]
  change (frameMem up 112#64).read64 _ = _
  unfold frameMem
  apply read64_eq_of_cells
  intro j
  have offset : (up.sp + 64#64 + BitVec.ofNat 64 j.val - (up.sp - 112#64)).toNat = 176 + j.val := by
    have cancel (p x : Word) : p + 64#64 + x - (p - 112#64) = 176#64 + x := by bv_omega
    rw [cancel, ← show BitVec.ofNat 64 176 = 176#64 from rfl, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  exact writeWords_outside _ _ _ _ _ (by rw [offset]; omega)

private theorem replaySave {base : Word} {up : Arm64.State}
    (pc : up.pc = base) (code : (update base).CodeLoaded up.mem) (live : up.status = .Running)
    (entered : updatePushed up = enteredState up 112#64) : LinkedPath up (updatePushed up) := by
  have status (t : Arm64.State) : (enteredState t 112#64).status = t.status := rfl
  have done := (congrArg Arm64.State.status entered).trans ((status up).trans live)
  have atEntry : up.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨_, native⟩ := fragment_replay update_frame.1 atEntry code done
  exact LinkedPath.from native (linkLocal (checkStraightLine_permitted update_frame.1))

set_option maxRecDepth 8192 in
private theorem openUpdate {base : Word} (call : Invocation base) (stage : OrdinaryUpdateStage base call.view) :
    OpenedUpdate call.view := by
  let s := call.view
  let up := updateEntry s
  let opened := updatePushed up
  have capacity : 1056 ≤ s.sp.toNat := call.caller.stackSpace
  have align : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp call.caller.stackAligned
  have sp : up.sp = s.sp - 304#64 := stage.stack
  have stack : up.sp - 112#64 = s.sp - 416#64 := by
    rw [sp, BitVec.sub_sub]
    rfl
  have aligned : up.spAligned = true := by
    change (up.sp &&& 15#64 == 0#64) = true
    rw [sp]
    exact beq_iff_eq.mpr (subAligned s.sp 304 (by omega) (by decide) align)
  have bottom : (up.sp - 112#64) &&& 15#64 = 0#64 := by
    rw [stack]
    exact subAligned s.sp 416 (by omega) (by decide) align
  have save (i : Fin 12) : up.mem.canWrite (up.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stack, show s.sp - 416#64 = call.memory.frame.base + 640#64 from frameAddress s 416 (by decide),
      BitVec.add_assoc, ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
    obtain ⟨_, native⟩ := stage.path
    exact native.keepsWritable _ 8 (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h)
      _ 8 (by change 640 + 8 * i.val + 8 ≤ 1056; have := i.isLt; omega))
  have entered : opened = enteredState up 112#64 := enter_code up _ aligned bottom save
  have native := replaySave stage.pc stage.text stage.running entered
  exact ⟨aligned, bottom, save, entered, stage.path.trans native⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ordinaryUpdateFront {base : Word} (call : Invocation base) : OrdinaryUpdateFront call.view call.message := by
  let s := call.view
  let up := updateEntry s
  let opened := updatePushed up
  let addr := call.memory.input.base
  have stage := ordinaryUpdateStage call
  obtain ⟨aligned, bottom, save, entered, events, native⟩ := openUpdate call stage
  have ctx : opened.readReg64 .x0 = s.sp - 304#64 := (congrArg (fun t : Arm64.State => t.readReg64 .x0) entered).trans stage.context
  have descriptor : opened.readReg64 .x1 = addr := (congrArg (fun t : Arm64.State => t.readReg64 .x1) entered).trans stage.descriptor
  have encoding := call.encoded.preserved call.caller.memory.layout call.caller.memory.extent call.caller.memory.inputValid
    (fun p h => native.frame_outside_exclusive call.scoped p (by
      rintro (digest | frame)
      · exact call.caller.memory.digestInput p ⟨digest, h⟩
      · exact call.caller.memory.frameInput p ⟨frame, h⟩))
  have count : opened.mem.read64 (s.sp - 304#64 + 64#64) = 0#64 := by
    have above := countAfterSave up entered
    have target := congrArg (· + 64#64) stage.stack
    exact (congrArg (fun p => opened.mem.read64 p) target.symm).trans
      (above.trans ((congrArg (fun p => up.mem.read64 p) target).trans stage.count))
  have header (off : Nat) (bound : off + 8 ≤ 16) :
      opened.mem.canRead (addr + 8#64 + BitVec.ofNat 64 off) 8 = true :=
    native.keepsReadable _ 8 (call.spanRead _ call.caller.memory.header_valid (fun _ h => .inl h) _ 8
      (by change off + 8 ≤ 16; exact bound))
  have atCount : s.sp - 304#64 + 64#64 = call.memory.frame.base + 816#64 := by
    rw [frameAddress s 304 (by decide), BitVec.add_assoc]
    rfl
  refine ⟨⟨aligned, bottom, save, ?_⟩, ⟨events, native⟩, encoding, ctx, descriptor⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [descriptor]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using header 0 (by decide)
  · rw [descriptor]
    exact (show ∀ q : Word, q + 8#64 + 8#64 = q + 16#64 by intro q; rw [BitVec.add_assoc]; rfl) addr ▸
      header 8 (by decide)
  · rw [ctx, atCount]
    exact native.keepsReadable _ 8 (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr h)) 816 8 (by change 816 + 8 ≤ 1056; decide))
  · rw [ctx, atCount]
    exact native.keepsWritable _ 8 (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h)
      816 8 (by change 816 + 8 ≤ 1056; decide))
  · rw [descriptor]
    exact encoding.count
  · rwa [ctx]

end Crypto.SHA512Blocks.ARM64.Caller
