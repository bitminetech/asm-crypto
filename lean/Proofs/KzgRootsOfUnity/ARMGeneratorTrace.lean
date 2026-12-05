import Proofs.KzgRootsOfUnity.ARMGenerator
import Proofs.KzgFrFromU64.ARMTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (BorrowScope)
open Crypto.Kzg.FrFromU64.ARM64 (Invocation call_ready return_frame actual_path finished SamePublic public_trace)

set_option maxRecDepth 65536 in
theorem generator_paired {base : Word} {borrow otherBorrow : State → BorrowScope}
    (a : Invocation (fromU64Base base) borrow) (b : Invocation (fromU64Base base) otherBorrow) (same : SamePublic a b) :
    ∃ events, events.length ≤ 240 ∧
      LinkedExecution (imageAt base) a.cpu events (finished a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (finished b.cpu) := by
  have left := call_ready a
  have right := call_ready b
  obtain ⟨aw, aMem, _, aPC, aLive⟩ := left.multiply
  obtain ⟨bw, bMem, _, bPC, bLive⟩ := right.multiply
  obtain ⟨_, _, _, aPath⟩ := actual_path a left aPC aLive (return_frame left aw aMem)
  obtain ⟨_, _, _, bPath⟩ := actual_path b right bPC bLive (return_frame right bw bMem)
  have equality := public_trace same aPath bPath
  have paired := lift_from_u64 bPath.linked
  rw [← equality] at paired
  refine ⟨_, ?_, lift_from_u64 aPath.linked, paired⟩
  simp only [List.length_append, List.length_singleton, aPath.entry.event_count, aPath.multiply.event_count,
    aPath.tail.event_count, Crypto.Kzg.FrMul.ARM64.verified_code.1]
  decide +kernel

end Crypto.Kzg.RootsOfUnity.ARM64
