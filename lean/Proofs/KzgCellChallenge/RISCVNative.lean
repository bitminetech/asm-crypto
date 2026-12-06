import Proofs.KzgCellChallenge.RISCVTranscript
import Proofs.KzgCellChallenge.RISCVSchedule

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Replay)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem native_sail {image : Image} {base : Addr} (c : FullInvocation image base) (env : c.Environment) :
    ∃ actual, ∃ inner, ∃ (head sha edge start body finish tail : List (List Access)),
      Scheduled env head sha edge start body finish tail inner actual ∧ Result c actual.1 ∧
      ∀ e ∈ head ++ sha ++ edge ++ start ++ body ++ finish ++ tail,
        ∀ a ∈ e, CallAccess c.toInvocation.scope (memoryEvent a) := by
  obtain ⟨workspace, events, path, built⟩ := reconstruct_transcript c.toInvocation
  obtain ⟨inner, hashed, edgeSHA, sha, hash⟩ := linked_hash built path
  obtain ⟨entry, mid, product, before, edge, start, body, tail, digest⟩ := linked_digest c built hash path
  obtain ⟨out, returned, epilogue, done⟩ := Crypto.Kzg.CellChallenge.RISCV64.finish built hash digest path
  obtain ⟨actual, scheduled, result, footprint⟩ := compose_schedule env path hash digest epilogue done
  exact ⟨actual, inner, events ++ edgeSHA, sha, edge, start, body, tail, returned, scheduled, result, footprint⟩

end Crypto.Kzg.CellChallenge.RISCV64
