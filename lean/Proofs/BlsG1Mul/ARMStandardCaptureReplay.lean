import Proofs.BlsG1Mul.ARMStandardEntry
import Proofs.BlsG1Mul.ARMStandardReplay

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem capture_replay {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : s.spAligned = true) (frameAligned : (s.sp-96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : _root_.Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true) :
    LinkedExecution base s (decodedEvents capture s) (captured s) := by
  have facts := capture_effect s aligned frameAligned writable
  exact fragment capture_code (by simpa [pc]) loaded (facts.live.trans live)

#print axioms capture_replay
end Crypto.BlsG1Mul.ARM64.Standard
