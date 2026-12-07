import Proofs.SHA512Blocks.ARM64OrdinaryLengthSite
import Proofs.SHA512Blocks.ARM64SeedDigest

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted)
open Crypto.SHA512Block.ARM64 (FinalReplay DigestOutputGrant)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Blocks.ARM64 (PubliclyAgrees)
open Crypto.SHA512OneShot.ARM64 (length_effect)

def Invocation.lastPad {base : Word} (call : Invocation base) := paddedFinal call.finalEntryState call.lengthWord
def Invocation.lastCore {base : Word} (call : Invocation base) := shortEntry call.lastPad
def Invocation.digestLoop {base : Word} (call : Invocation base) := digestStart call.lastPad

theorem ordinaryFinalPreparation {base : Word} (call : Invocation base) :
    FinalPreparationGrants call.finalEntryState call.lengthWord :=
  ⟨(ordinaryFinalSite call).frame, (ordinaryPaddingSite call).grants,
    fun long => (ordinaryFinalExtra call long).compression,
    fun long => (ordinaryFinalExtra call long).clear,
    (ordinaryLengthSite call).encode⟩

structure OrdinaryLast (base : Word) (call : Invocation base) : Prop where
  path : LinkedPath call.view call.lastCore
  paddedPC : call.lastPad.pc = base + 464#64 + 152#64
  live : call.lastCore.status = .Running
  output : call.lastPad.readReg64 .x20 = call.view.readReg64 .x1
  inputs : OrdinaryPaddingCall call call.lastCore
  compression : Subcall call.lastCore 1#64

set_option maxRecDepth 8192 in
theorem ordinaryLast {base : Word} (call : Invocation base) : OrdinaryLast base call := by
  let p := call.lastPad
  let t := call.lastCore
  have entry := ordinaryFinalSite call
  have length := ordinaryLengthSite call
  obtain ⟨before, pc, live, code⟩ := finalPreparation_replays call.finalEntryState (ordinaryFinalPreparation call)
    entry.pc entry.text entry.running
  obtain ⟨_, args, branch⟩ := shortEntry_replay pc live code
  have argsPath := LinkedPath.from args (linkLocal (checkStraightLine_permitted shortArgs_checked))
  have path := entry.path.trans (before.trans (argsPath.trans (LinkedPath.from branch (by decide +kernel))))
  have called := shortEntry_effect p pc
  have values := length_effect call.lengthSite call.lengthWord length.encode
  have body : t.pc = base + 704#64 := by
    rw [show t.pc = _ from called.target, BitVec.add_assoc]
    rfl
  have counter : t.readReg64 .x2 = base + 2344#64 := by
    rw [show t.readReg64 .x2 = _ from called.countPointer, BitVec.add_assoc]
    rfl
  have inputs : OrdinaryPaddingCall call t :=
    ⟨path, called.status.trans live, body,
      called.stack.trans (values.stack.trans length.stack),
      called.context.trans (values.context.trans length.context),
      called.data.trans (values.buffer.trans length.buffer), counter⟩
  exact ⟨path, pc, inputs.live, values.output.trans length.output, inputs, ordinaryPaddingBorrow call inputs⟩

structure OrdinaryDigestLoop (base : Word) (call : Invocation base) : Prop where
  path : LinkedPath call.view call.digestLoop
  pc : call.digestLoop.pc = base + 464#64 + 172#64
  live : call.digestLoop.status = .Running
  text : (final (base + 464#64)).CodeLoaded call.digestLoop.mem
  context : call.digestLoop.readReg64 .x19 = call.view.sp - 304#64
  output : call.digestLoop.readReg64 .x20 = call.view.readReg64 .x1
  grants : DigestOutputGrant call.digestLoop

private theorem resetDecoded : checkStraightLine final 168 digestReset = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem ordinaryDigestLoop {base : Word} (call : Invocation base) : OrdinaryDigestLoop base call := by
  let t := call.digestLoop
  have last := ordinaryLast call
  have agreement : PubliclyAgrees call.lastCore call.lastCore := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨_, _, replay, _, forms, _⟩ := last.compression.publicTrace last.compression agreement
  have prior := last.path.trans (LinkedPath.from replay (linkLocal forms))
  obtain ⟨events, done⟩ := prior
  have arrived := shortEntry_effect call.lastPad last.paddedPC
  have result := last.compression.result
  have next : (shortReturned call.lastPad).pc = base + 464#64 + 168#64 := result.returns.trans arrived.link
  have live : (shortReturned call.lastPad).status = .Running := result.running.trans last.live
  have resetAlive (s : Arm64.State) : (runDecoded digestReset s).status = s.status := rfl
  have awake : t.status = .Running := (resetAlive _).trans live
  have image := call.codeSlice (final (base + 464#64)) 464 rfl (by
    change 464 + (final 0#64).code.length ≤ 2352
    decide +kernel) call.caller.image.final
  have reset : FinalReplay Crypto.SHA512CallerRebindImage.ARM64.final (base + 464#64)
      (shortReturned call.lastPad) t := FinalReplay.fragment resetDecoded next (done.keepsCode image) awake
  have text := reset.keepCode (done.keepsCode image)
  obtain ⟨_, _, r, shapes⟩ := reset
  obtain ⟨wholeEvents, whole⟩ := (show LinkedPath call.view (shortReturned call.lastPad) from ⟨events, done⟩).trans
    (LinkedPath.from r (linkLocal shapes))
  have pointers := digestStart_pointers call.lastPad last.paddedPC last.compression
  have context : t.readReg64 .x19 = call.view.sp - 304#64 := pointers.1.trans last.inputs.context
  have target : t.readReg64 .x20 = call.view.readReg64 .x1 := pointers.2.trans last.output
  have index_zero (s : Arm64.State) : (runDecoded digestReset s).readReg64 .x10 = 0#64 := rfl
  refine ⟨⟨wholeEvents, whole⟩, digestStart_pc call.lastPad last.paddedPC last.compression, awake,
    text, context, target, ⟨index_zero _, ?_, ?_, ?_⟩⟩
  · intro i
    rw [context, frameAddress call.view 304 (by decide), wordOffset, BitVec.add_assoc,
      ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add]
    exact whole.keepsReadable _ 8 (call.spanRead _ call.caller.memory.frameValid (fun _ hit => .inr (.inr hit))
      _ 8 (by change 752 + 8 * i.val + 8 ≤ 1056; have := i.isLt; omega))
  · intro i
    rw [target]
    exact whole.keepsWritable _ 8 (call.spanWrite _ call.caller.memory.digestValid (fun _ hit => .inl hit)
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 64; have := i.isLt; omega))
  · intro i j
    rw [context, target, frameAddress call.view 304 (by decide), wordOffset,
      BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    let address := call.memory.frame.base + BitVec.ofNat 64 (752 + (8 * i.val + j.val))
    have frame : call.memory.frame.Contains address := caller_region_contains_offset _ call.caller.memory.frameValid _
      (by change 752 + (8 * i.val + j.val) < 1056; have := i.isLt; have := j.isLt; omega)
    exact caller_outside_delta call.memory.digest call.caller.memory.digestValid address
      (fun out => call.caller.memory.digestFrame address ⟨out, frame⟩)

end Crypto.SHA512Blocks.ARM64.Caller
