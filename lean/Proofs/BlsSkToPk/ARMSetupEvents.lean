import Proofs.BlsSkToPk.ARMDecision
import Proofs.BlsG1Neg.ARM64CopyTrace

namespace Crypto.BlsSkToPk.ARM64
open Arm64
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Uncompress.ARM64 (setupEvents)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem generatorSetup_events (s : State) :
    decodedEvents generatorSetup s = setupEvents s.sp s.pc 3 := by
  rw [generator_setup_bytes]
  rfl

theorem oneSetup_events (s : State) :
    decodedEvents oneSetup s = setupEvents s.sp s.pc 3 := by
  rw [one_setup_bytes]
  rfl

theorem mulArgs_events (s : State) :
    decodedEvents mulArgs s = setupEvents s.sp s.pc 3 := by
  rw [mulArgs_bytes]
  rfl

theorem compressArgs_events (s : State) :
    decodedEvents compressArgs s = setupEvents s.sp s.pc 2 := by
  rw [compressArgs_bytes]
  rfl

theorem success_events (s : State) :
    decodedEvents success s = setupEvents s.sp s.pc 1 := by
  rw [success_bytes]
  rfl

end Crypto.BlsSkToPk.ARM64
