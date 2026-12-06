import Proofs.SHA512OneShot.RISCV64CallerBlockDispatchSail
import Proofs.SHA512Block.RISCV64SeedInitPublicTrace
import Proofs.SHA512Block.RISCV64SeedUpdateCallSail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_observed)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem callerUpdateArgs_trace {base : Addr} (call : Invocation base) :
    ∃ events, BorrowedSailTrace call.memory.scope.protected call.view events (seedWrapperUpdateEntry call.view) := by
  let init := wrapperInitSail_fromCaller call
  have save := borrowedSegment_observed init.save (by decide +kernel) (by decide +kernel)
    seedWrapperSave_decode call.scoped
  have args := borrowedSegment_observed init.args (by decide +kernel) (by decide +kernel) seedWrapperInitArgs_decode
    (call.scoped.preserved save.permissions)
  have opened := save.append args
  obtain ⟨_, initialized, _, _⟩ := seedInitCall_sailTracePublic_count init.leaf init.leaf
    (call.scoped.preserved opened.permissions) (call.scoped.preserved opened.permissions) ⟨rfl, fun _ _ => rfl⟩
  have thenInit := opened.append initialized
  have update := borrowedSegment_observed (wrapperUpdateSailArgs call) (by decide +kernel) (by decide +kernel)
    seedWrapperUpdateArgs_decode (call.scoped.preserved thenInit.permissions)
  exact ⟨_, thenInit.append update⟩

set_option maxRecDepth 8192 in
theorem callerUpdateBlockSite_trace {base : Addr} (call : Invocation base) :
    ∃ events, BorrowedSailTrace call.memory.scope.protected call.view events call.updateBlockSite := by
  obtain ⟨_, args⟩ := callerUpdateArgs_trace call
  have enter := borrowedSegment_observed (updateSaveSail_fromCaller call) (by decide +kernel) (by decide +kernel)
    seedUpdateSave_decode (call.scoped.preserved args.permissions)
  have opened := args.append enter
  have descriptor := borrowedSegment_observed (descriptorSail_fromCaller call) (by decide +kernel) (by decide +kernel)
    initial_decode (call.scoped.preserved opened.permissions)
  exact ⟨_, opened.append descriptor⟩

set_option maxRecDepth 8192 in
theorem callerUpdateBlockGate_trace {base : Addr} (call : Invocation base) :
    ∃ events, BorrowedSailTrace call.memory.scope.protected call.view events (fullGate call.updateBlockSite) := by
  obtain ⟨_, opened⟩ := callerUpdateBlockSite_trace call
  have gate := borrowedSegment_observed (callerBlockGate call) (by decide +kernel) (by decide +kernel)
    checkBlocks_decode (call.scoped.preserved opened.permissions)
  exact ⟨_, opened.append gate⟩

set_option maxRecDepth 8192 in
theorem callerUpdateBlockCall_trace {base : Addr} (call : Invocation base)
    (active : (messageBlocks call.message.bytes.data).length ≠ 0) :
    ∃ events, BorrowedSailTrace call.memory.scope.protected call.view events (fullCall call.updateBlockSite) := by
  obtain ⟨_, gate⟩ := callerUpdateBlockGate_trace call
  have launched := borrowedSegment_observed (callerBlockCall call active) (by decide +kernel) (by decide +kernel)
    updateFullCall_sailDecode (call.scoped.preserved gate.permissions)
  exact ⟨_, gate.append launched⟩

end Crypto.SHA512OneShot.RISCV64
