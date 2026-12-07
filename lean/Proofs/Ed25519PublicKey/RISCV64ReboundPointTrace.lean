import Proofs.Ed25519PublicKey.RISCV64ReboundPointResult
import Proofs.Ed25519PublicKey.RISCV64PointMulPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Addr reg_zero)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

set_option maxRecDepth 8192 in
theorem reboundPointTrace_matched {rootS rootT expandedS expandedT : CPU} {scope : BorrowScope}
    (nativeS : CallerPointMulRun scope rootS (reboundPointEntry expandedS))
    (nativeT : CallerPointMulRun scope rootT (reboundPointEntry expandedT))
    (rootRightsS : ScopedPermissions scope rootS.mem)
    (rootRightsT : ScopedPermissions scope rootT.mem)
    (prefixS : BorrowedPhase scope.protected rootS (reboundPointEntry expandedS))
    (prefixT : BorrowedPhase scope.protected rootT (reboundPointEntry expandedT))
    (same : PublicFlow [0, 2, 10, 11, 12]
      (reboundPointEntry expandedS) (reboundPointEntry expandedT)) :
    ∃ events,
      BorrowedSailTrace scope.protected (reboundPointEntry expandedS) events (mulReturned (reboundPointEntry expandedS)) ∧
      BorrowedSailTrace scope.protected (reboundPointEntry expandedT) events (mulReturned (reboundPointEntry expandedT)) ∧
      events.length ≤ 256 * 262976 + 256 := by
  obtain ⟨pa, ga, _, _, _, _⟩ := nativeS
  obtain ⟨pb, gb, _, _, _, _⟩ := nativeT
  exact pointMul_sailTracePublic_count pa pb (rootRightsS.preserved prefixS.permissions)
    (rootRightsT.preserved prefixT.permissions) same ga gb

end Crypto.Ed25519.PublicKey.RISCV64
