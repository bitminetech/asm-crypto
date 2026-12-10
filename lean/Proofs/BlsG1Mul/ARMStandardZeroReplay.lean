import Proofs.BlsG1Mul.ARMZero
import Proofs.BlsG1Mul.ARMStandardReplay

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem zero_replay {base : BitVec 64} {s : State} {off : Nat} {dst : BitVec 12}
    (checked : Crypto.Poly1305.ARM64.checkStraightLine program off (zeroCode dst) = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (writes : ∀ i : Fin 6, s.mem.canWrite (s.sp + dst.zeroExtend 64 + BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true) :
    LinkedExecution base s (decodedEvents (zeroCode dst) s) (runDecoded (zeroCode dst) s) := by
  exact fragment checked pc loaded ((zero_output s dst writes).live.trans live)

#print axioms zero_replay
end Crypto.BlsG1Mul.ARM64.Standard
