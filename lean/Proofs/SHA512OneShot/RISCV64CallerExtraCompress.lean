import Proofs.SHA512OneShot.RISCV64CallerPadDispatch
import Proofs.SHA512OneShot.RISCV64FixedBufferCompression

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Digest (firstPadBlock)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)

private structure OptionalCallTrace {base : Addr} (call : Invocation base) where
  events : List (List Crypto.RISCV64.Access)
  path : BorrowedSailTrace call.memory.scope.protected call.view events call.optionalEntry

set_option maxRecDepth 8192 in
noncomputable def callerOptionalCompress {base : Addr} (call : Invocation base) (long : 112 ≤ call.tail) :
    CompressorPlacement 1 call.optionalEntry := by
  let branch := padDecision call.padded
  let entry := call.optionalEntry
  let root := call.floor
  have final := finalEntryGeometry call
  have native := finalCompressorsFromCaller call
  have pad := callerPaddedEffect call
  have chosen := paddingDecision_effect call.padded call.countWord (callerPaddedCount call)
  have callShape := extraBlockCall_effect branch
  have whereEntry : entry.pc = base + 704#64 := by
    rw [show entry.pc = _ from callShape.cursor, callerExtraCallPC call long]
    simp only [BitVec.add_assoc]
    rfl
  have hash : entry.reg 10#5 = root + 864#64 :=
    callShape.hash.trans (chosen.context.trans (pad.context.trans final.context))
  have data : entry.reg 11#5 = root + 936#64 :=
    callShape.input.trans (chosen.buffer.trans (pad.buffer.trans final.buffer))
  have result : Nonempty (OptionalCallTrace call) := by
    obtain ⟨events, path⟩ := callerExtraCall_trace call long
    exact ⟨⟨events, path⟩⟩
  exact fixedBufferCompressorPlacement call whereEntry native.firstBase hash data _
    (native.first long) (Classical.choice result).path

abbrev Invocation.extraReturn {base : Addr} (call : Invocation base) := padExtraReturn call.padded

set_option maxRecDepth 8192 in
theorem callerOptionalReturn_trace {base : Addr} (call : Invocation base) (long : 112 ≤ call.tail) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.extraReturn := by
  obtain ⟨_, prior⟩ := callerExtraCall_trace call long
  have placed := callerOptionalCompress call long
  have core := (finalCompressorsFromCaller call).first long
  have loop := deriveLoopInputs _ _ (compressorOperands _ _ core) core.fit
  have rights := call.scoped.preserved prior.permissions
  obtain ⟨_, done, _, _⟩ := runCompressor_sailTracePublic [firstPadBlock call.message.bytes.data]
    [firstPadBlock call.message.bytes.data] rfl placed placed loop loop rights rights ⟨rfl, fun _ _ => rfl⟩
  exact ⟨_, prior.append done⟩

theorem optionalReturnPC {base : Addr} (call : Invocation base) (long : 112 ≤ call.tail) :
    call.extraReturn.pc = base + 384#64 + 104#64 := by
  have ready := (finalCompressorsFromCaller call).first long
  have abi := runCompressor_one call.optionalEntry _ ready
  have link := (extraBlockCall_effect (padDecision call.padded)).link
  rw [show call.extraReturn.pc = _ from abi.returns, show call.optionalEntry.reg 1#5 = _ from link,
    callerExtraCallPC call long, BitVec.add_assoc]
  rfl

end Crypto.SHA512OneShot.RISCV64
