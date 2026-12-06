import Proofs.SHA512OneShot.RISCV64CallerFinalReturn
import Proofs.Ed25519PublicKey.RISCV64SHAWrapperReturnAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (aligned_add reservedStack)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (SHAWrapperReturnMemory seedSHAWrapperReturn_fromMemory CallerText forwardEven)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.entry

set_option maxRecDepth 8192 in
private theorem wrapperFinalABI {base : Addr} (call : Invocation base) :
    CallABIResult call.finalState (wrapperFinalOut call.view call.message) := by
  have ready := wrapperFromCaller call
  have geometry : FinalABIInput call.finalState (call.countWord.toNat % 128) := by
    rw [callerTailSize call]
    exact ready.finalizeABI
  have result := (runFinalize_abi call.finalState call.countWord _ _ ready.final geometry).1
  rw [callerTailSize call] at result
  exact result

set_option maxRecDepth 8192 in
private theorem wrapperFinalStack {base : Addr} (call : Invocation base) :
    call.finalState.reg 2#5 = reservedStack call.view 208 := by
  have saved := (finalEntryGeometry call).saved
  have le : call.floor + 752#64 = reservedStack call.view 208 - 112#64 := by
    change call.view.reg 2#5 - 1184#64 + 752#64 = call.view.reg 2#5 - 320#64 - 112#64
    rw [BitVec.sub_sub, show 320#64 + 112#64 = 432#64 from rfl,
      show 1184#64 = 432#64 + 752#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have same : call.finalState.reg 2#5 - 112#64 = reservedStack call.view 208 - 112#64 := saved.trans le
  simpa only [BitVec.sub_add_cancel] using congrArg (· + 112#64) same

set_option maxRecDepth 8192 in
theorem callerWrapperReturnMemory {base : Addr} (call : Invocation base) :
    SHAWrapperReturnMemory base (wrapperFinalOut call.view call.message) := by
  let out := wrapperFinalOut call.view call.message
  let root := call.floor
  have abi := wrapperFinalABI call
  have pc : out.pc = base + 54#64 := abi.returns.trans (finalEntryGeometry call).link
  have stack : out.reg 2#5 + 208#64 = root + 1072#64 := by
    rw [show out.reg 2#5 = _ from abi.stack, wrapperFinalStack call]
    change (call.view.reg 2#5 - 320#64) + 208#64 = call.view.reg 2#5 - 1184#64 + 1072#64
    rw [show 320#64 = 112#64 + 208#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel,
      show 1184#64 = 112#64 + 1072#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  obtain ⟨_, path⟩ := callerFinalizeDone_trace call
  have table := (call.codeSlice image 0 88 (by decide) (by decide) (by decide +kernel)
    (by simpa using call.caller.code.entryCode)).native path
  have text : CallerText image base 88 out := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using table
  refine ⟨text, pc, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 54 (by omega) (by decide)
  · rw [stack]
    exact (callerFrameRAM call).offset (k := 1072) (size := 104) (by decide) (by decide)
  · rw [stack]
    exact aligned_add _ _ (callerFrameAligned call) (by decide)
  · intro j h
    rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 1072 = 1072#64 from rfl, ← BitVec.ofNat_add]
    exact callerFrameReadable call path _ (by omega)

noncomputable def callerWrapperPlacement {base : Addr} (call : Invocation base) :
    WrapperSailPlacement call.view call.message :=
  let begin := wrapperInitSail_fromCaller call
  let last := seedSHAWrapperReturn_fromMemory (callerWrapperReturnMemory call)
  ⟨begin.save, begin.args, begin.leaf, wrapperUpdateSailArgs call, callerUpdateCallPlacement call,
    callerFinalArgsPlacement call, callerFinalizePlacement call, last.status, last.leave⟩

end Crypto.SHA512OneShot.RISCV64
