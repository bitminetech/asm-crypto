import Proofs.BlsG1Mul.ARMOneReplay
import Proofs.BlsG1Mul.ARMStandardReplay

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (pairCode copiedPairs copyPairState copy_pairs pair_frame WordGrants)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem one_replay {base : BitVec 64} {s : State} {off : Nat} {delta : BitVec 64} {dst : BitVec 12}
    (checked : Crypto.Poly1305.ARM64.checkStraightLine program off (oneCode delta dst) = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (grants : WordGrants s.mem (pool s delta) (destination s dst) 6) :
    LinkedExecution base s (decodedEvents (oneCode delta dst) s) (runDecoded (oneCode delta dst) s) := by
  exact fragment checked pc loaded ((one_frame s delta dst grants).2.1.trans live)

#print axioms one_replay
end Crypto.BlsG1Mul.ARM64.Standard
