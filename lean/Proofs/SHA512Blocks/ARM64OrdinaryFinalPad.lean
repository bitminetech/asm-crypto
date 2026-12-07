import Proofs.SHA512Blocks.ARM64OrdinaryUpdatedData
import Proofs.SHA512OneShot.ARM64PadBlock
import Proofs.SHA512Block.ARM64SeedFrameAbove

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells writeWords_outside)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512OneShot.ARM64 (PadInput)

def Invocation.finalStart {base : Word} (call : Invocation base) := finalStarted call.finalEntryState

structure OrdinaryPaddingSite (base : Word) (call : Invocation base) : Prop where
  path : LinkedPath call.view call.finalStart
  pc : call.finalStart.pc = base + 504#64
  running : call.finalStart.status = .Running
  text : (final (base + 464#64)).CodeLoaded call.finalStart.mem
  stack : call.finalStart.sp = call.view.sp - 400#64
  context : call.finalStart.readReg64 .x19 = call.view.sp - 304#64
  output : call.finalStart.readReg64 .x20 = call.view.readReg64 .x1
  buffer : call.finalStart.readReg64 .x21 = call.view.sp - 304#64 + 72#64
  grants : PadInput call.finalStart call.lengthWord

private theorem keepsFinalContext {base : Word} (call : Invocation base) (off : Nat) (bound : off < 200) :
    call.finalStart.mem.cells (call.view.sp - 304#64 + BitVec.ofNat 64 off) =
      call.updatedState.mem.cells (call.view.sp - 304#64 + BitVec.ofNat 64 off) := by
  let entry := call.finalEntryState
  let p := call.view.sp - 304#64 + BitVec.ofNat 64 off
  have site := ordinaryFinalSite call
  have after : call.finalStart.mem = frameMem entry 96#64 :=
    (finalArgs_effect (finalSaved entry)).memory.trans (seedFrame_enter .finalize entry site.frame).memory
  have untouched : (frameMem entry 96#64).cells p = entry.mem.cells p := by
    unfold frameMem
    apply writeWords_outside
    have address : entry.sp - 96#64 = call.view.sp - 400#64 := by rw [show entry.sp = _ from site.stack, BitVec.sub_sub]; rfl
    change 96 ≤ (p - (entry.sp - 96#64)).toNat
    have cancel (sp x : Word) : sp - 304#64 + x - (sp - 400#64) = BitVec.ofNat 64 96 + x := by bv_omega
    rw [address]
    change 96 ≤ (call.view.sp - 304#64 + BitVec.ofNat 64 off - (call.view.sp - 400#64)).toNat
    rw [cancel, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact (congrArg (fun m : Arm64.Memory => m.cells p) after).trans
    (untouched.trans (congrArg (fun m : Arm64.Memory => m.cells p) site.memory))

private theorem finalCount {base : Word} (call : Invocation base) :
    call.finalStart.mem.read64 (call.view.sp - 304#64 + 64#64) = call.lengthWord := by
  have word : call.finalStart.mem.read64 (call.view.sp - 304#64 + 64#64) =
      call.updatedState.mem.read64 (call.view.sp - 304#64 + 64#64) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact keepsFinalContext call _ (by have := j.isLt; omega)
  exact word.trans (ordinaryUpdatedData call).count

set_option maxRecDepth 8192 in
theorem ordinaryPaddingSite {base : Word} (call : Invocation base) : OrdinaryPaddingSite base call := by
  let entry := call.finalEntryState
  let start := call.finalStart
  let s := call.view
  let stack := call.memory.frame
  have site := ordinaryFinalSite call
  obtain ⟨opening, position, live⟩ := start_replays (base + 464#64) entry site.frame site.pc site.text site.running
  have code := opening.keepCode site.text
  obtain ⟨_, _, native, forms⟩ := opening
  obtain ⟨events, path⟩ := site.path.trans (LinkedPath.from native (linkLocal forms))
  have shape := finalStart_effect entry site.frame
  have ctx : start.readReg64 .x19 = s.sp - 304#64 := shape.1.trans site.buffer
  have out : start.readReg64 .x20 = s.readReg64 .x1 := shape.2.1.trans site.output
  have buffer : start.readReg64 .x21 = s.sp - 304#64 + 72#64 := shape.2.2.trans (congrArg (· + 72#64) site.buffer)
  have frame : start.sp = s.sp - 400#64 := by
    have saved : (finalSaved entry).sp = entry.sp - 96#64 := by
      have h := (seedFrame_enter .finalize entry site.frame).stack
      exact h.trans (BitVec.sub_zero _)
    rw [show start.sp = _ from (finalArgs_effect (finalSaved entry)).stack, saved, show entry.sp = _ from site.stack,
      BitVec.sub_sub]
    rfl
  have canWrite (off : Nat) (fits : off < 128) :
      start.mem.canWrite (start.readReg64 .x21 + BitVec.ofNat 64 off) 1 = true := by
    rw [buffer, frameAddress s 304 (by decide), BitVec.add_assoc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← show BitVec.ofNat 64 72 = 72#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact path.keepsWritable _ 1 (call.spanWrite stack call.caller.memory.frameValid (fun _ h => .inr h)
      _ 1 (by change 752 + (72 + off) + 1 ≤ 1056; omega))
  have countReadable : start.mem.canRead (start.readReg64 .x19 + 64#64) 8 = true := by
    rw [ctx, frameAddress s 304 (by decide), BitVec.add_assoc]
    exact path.keepsReadable _ 8 (call.spanRead stack call.caller.memory.frameValid (fun _ h => .inr (.inr h))
      816 8 (by change 816 + 8 ≤ 1056; decide))
  have mask : call.lengthWord &&& 127#64 = BitVec.ofNat 64 (call.lengthWord.toNat % 128) := by
    apply BitVec.eq_of_toNat_eq
    have tiny : call.lengthWord.toNat % 128 < 2^64 :=
      (Nat.mod_lt _ (by decide : 0 < 128)).trans (by decide)
    rw [tailCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt tiny]
  refine ⟨⟨events, path⟩, position.trans ?_, live, code, frame, ctx, out, buffer, ⟨⟨?_, countReadable, ?_⟩, ?_⟩⟩
  · rw [BitVec.add_assoc]
    rfl
  · rw [ctx]
    exact finalCount call
  · rw [mask]
    exact canWrite _ (Nat.mod_lt _ (by decide))
  · intro off _ fit
    exact canWrite off fit

theorem finalStart_chain {base : Word} (call : Invocation base) (i : Fin 8) :
    call.finalStart.mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
      call.chain.words.get i := by
  apply Eq.trans _ ((ordinaryUpdatedData call).hash i)
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact keepsFinalContext call (8 * i.val + j.val) (by have := i.isLt; have := j.isLt; omega)

theorem finalStart_payload {base : Word} (call : Invocation base) (i : Fin (call.message.bytes.size % 128)) :
    call.finalStart.mem.read8 (call.finalStart.readReg64 .x21 + BitVec.ofNat 64 i.val) =
      call.message.bytes[(128 * (call.message.bytes.size / 128)) + i.val]!.toBitVec := by
  have atPad := ordinaryPaddingSite call
  rw [atPad.buffer, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
  have kept := keepsFinalContext call (72 + i.val) (by have := i.isLt; have := Nat.mod_lt call.message.bytes.size (by decide : 0 < 128); omega)
  refine (read8_of_cell _ kept).trans ?_
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact (ordinaryUpdatedData call).payload i

end Crypto.SHA512Blocks.ARM64.Caller
