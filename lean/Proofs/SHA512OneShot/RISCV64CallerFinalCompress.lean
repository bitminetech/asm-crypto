import Proofs.SHA512OneShot.RISCV64CallerLengthReverse
import Proofs.SHA512OneShot.RISCV64FinalizeDigestSail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Digest (lastPadBlock)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace segmentFromLoadedText forwardEven borrowedSegment_observed)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

abbrev Invocation.lengthWritten {base : Addr} (call : Invocation base) := writeEncodedLength call.lengthEntry
abbrev Invocation.lastCall {base : Addr} (call : Invocation base) := digestCall call.lengthEntry
abbrev Invocation.lastReturned {base : Addr} (call : Invocation base) := digestReturn call.lengthEntry

structure FinalCompressGeometry {base : Addr} (call : Invocation base) : Prop where
  writtenPC : call.lengthWritten.pc = base + 384#64 + 222#64
  pc : call.lastCall.pc = base + 704#64
  link : call.lastCall.reg 1#5 = base + 384#64 + 232#64
  hash : call.lastCall.reg 10#5 = call.floor + 864#64
  source : call.lastCall.reg 11#5 = call.floor + 936#64

set_option maxRecDepth 8192 in
theorem callerFinalCompressGeometry {base : Addr} (call : Invocation base) : FinalCompressGeometry call := by
  have length := writeEncodedLength_result call.lengthEntry call.countWord (callerLengthFound call)
  have args := enterSeedCompressor_effect call.lengthWritten
  have staged := callerLengthGeometry call
  have whereLength : call.lengthWritten.pc = base + 384#64 + 222#64 := by
    rw [length.cursor, staged.pc, BitVec.add_assoc]
    rfl
  refine ⟨whereLength, ?_, ?_, args.context.trans ((length.regs _ (.inl rfl)).trans staged.context),
    args.buffer.trans ((length.regs _ (.inr (.inr (.inl rfl)))).trans staged.buffer)⟩
  · rw [show call.lastCall.pc = _ from args.pc, whereLength]
    simp only [BitVec.add_assoc]
    rfl
  · rw [show call.lastCall.reg 1#5 = _ from args.returns, whereLength, BitVec.add_assoc]
    rfl

private structure LengthEncodedTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.lengthWritten

set_option maxRecDepth 8192 in
noncomputable def callerFinalCompressCall {base : Addr} (call : Invocation base) :
    SegmentAccess enterSeedCompressorImage enterSeedCompressor call.lengthWritten call.lastCall := by
  have reachable : Nonempty (LengthEncodedTrace call) := by
    obtain ⟨es, run⟩ := callerLengthWritten_trace call
    exact ⟨⟨es, run⟩⟩
  let path := (Classical.choice reachable).path
  have text := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  have pc := (callerFinalCompressGeometry call).writtenPC
  have even : call.lengthWritten.pc.toNat % 2 = 0 := by
    rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 222 (forwardEven _ 384 (by omega) (by decide)) (by decide)
  have split : image.take 72 ++ enterSeedCompressorImage ++ image.drop 76 = image := by decide +kernel
  exact segmentFromLoadedText (base + 384#64) (image.take 72) enterSeedCompressorImage (image.drop 76)
    enterSeedCompressor pc even (by rw [split]; exact text.loaded) 310 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

theorem callerFinalCompressCall_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.lastCall := by
  obtain ⟨_, prior⟩ := callerLengthWritten_trace call
  have gone := borrowedSegment_observed (callerFinalCompressCall call) (by decide +kernel) (by decide +kernel)
    seedCompressCall_decode (call.scoped.preserved prior.permissions)
  exact ⟨_, prior.append gone⟩

private structure FinalCallTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.lastCall

set_option maxRecDepth 8192 in
noncomputable def callerFinalCompression {base : Addr} (call : Invocation base) : CompressorPlacement 1 call.lastCall := by
  have reached : Nonempty (FinalCallTrace call) := by
    obtain ⟨es, run⟩ := callerFinalCompressCall_trace call
    exact ⟨⟨es, run⟩⟩
  have native := finalCompressorsFromCaller call
  have shape := callerFinalCompressGeometry call
  exact fixedBufferCompressorPlacement call shape.pc native.lastBase shape.hash shape.source _
    native.last (Classical.choice reached).path

set_option maxRecDepth 8192 in
theorem callerFinalCompressed_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.lastReturned := by
  obtain ⟨_, prior⟩ := callerFinalCompressCall_trace call
  have ready := (finalCompressorsFromCaller call).last
  have loop := deriveLoopInputs _ _ (compressorOperands _ _ ready) ready.fit
  let placement := callerFinalCompression call
  have rights := call.scoped.preserved prior.permissions
  obtain ⟨_, done, _, _⟩ := runCompressor_sailTracePublic [lastPadBlock call.message.bytes.data]
    [lastPadBlock call.message.bytes.data] rfl placement placement loop loop rights rights ⟨rfl, fun _ _ => rfl⟩
  exact ⟨_, prior.append done⟩

theorem callerFinalReturnedPC {base : Addr} (call : Invocation base) :
    call.lastReturned.pc = base + 384#64 + 232#64 := by
  have abi := runCompressor_one call.lastCall _ (finalCompressorsFromCaller call).last
  exact abi.returns.trans (callerFinalCompressGeometry call).link

end Crypto.SHA512OneShot.RISCV64
