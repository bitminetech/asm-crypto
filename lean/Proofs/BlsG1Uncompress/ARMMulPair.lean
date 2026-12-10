import Proofs.BlsFpMul.ARMStandardPath
import Proofs.BlsFpMul.ARMStandardPublic

namespace Crypto.BlsG1Uncompress.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFpMul.ARM64 (stagedCode)
open Crypto.BlsFpMul.ARM64.StandardCall (Invocation run pathOfRun serialFacts stepCount)
open Crypto.BlsFpMul.ARM64.StandardPublic (program public_trace)
open Crypto.BlsFpMul.ARM64.StandardTrace (publicArgs)

/-- The field multiplication invoked by the decoder follows the same bounded
instruction trace when its public addresses and return continuation agree. -/
theorem paired_mul_replay {base : BitVec 64} (a b : Invocation base)
    (same : PublicRegisters (publicArgs .entry) a.cpu b.cpu) :
    ∃ events : List InstructionObservation,
      events.length = 456 ∧ Replay (program base) a.cpu stagedCode events (run a.cpu) ∧
        Replay (program base) b.cpu stagedCode events (run b.cpu) := by
  obtain ⟨_, factsA⟩ := serialFacts a
  obtain ⟨_, factsB⟩ := serialFacts b
  obtain ⟨eventsA, walkA⟩ := pathOfRun a factsA.running
  obtain ⟨eventsB, walkB⟩ := pathOfRun b factsB.running
  have equal := public_trace walkA walkB same
  refine ⟨eventsA, ?_, walkA, equal.symm ▸ walkB⟩
  rw [walkA.event_count, stepCount]

end Crypto.BlsG1Uncompress.ARM64
