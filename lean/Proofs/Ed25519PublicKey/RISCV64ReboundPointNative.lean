import Proofs.Ed25519PublicKey.RISCV64ReboundPointReference
import Proofs.Ed25519PublicKey.RISCV64PointMulABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey (CallerGeometry basePoint linkedBasePoint pruneScalar scalarMul)
open Crypto.Reference.SHA512Block (hashSeed)

set_option maxRecDepth 8192 in
theorem reboundPoint_reference {s expanded : CPU} {scope : BorrowScope} {seed : Vector UInt8 32}
    (dispatch : ReboundPointView s expanded seed)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (path : BorrowedPhase scope.protected s (reboundPointEntry expanded))
    (ro : ∀ j : Fin 128, ((s.mem.perm (s.pc + 6448#64 + BitVec.ofNat 64 j.val)).w &&
      !(s.mem.perm (s.pc + 6448#64 + BitVec.ofNat 64 j.val)).x) = false)
    (literal : pointAt s (s.pc + 6448#64) = linkedBasePoint)
    (native : CallerPointMulRun scope s (reboundPointEntry expanded)) :
    let call := reboundPointEntry expanded
    (pointAt (mulReturned call) (s.reg 2#5 - 240#64)).point =
      scalarMul basePoint 256 (pruneScalar (hashSeed seed)) := by
  let call := reboundPointEntry expanded
  obtain ⟨_, rounds, snapshot, outside, _, _⟩ := native
  let inv := reboundPoint_operands dispatch geometry path ro literal rounds
  have actual := pointMulReturned_point call basePoint (pruneScalar (hashSeed seed)) snapshot
    (reboundMul_referenceInput call inv) outside
  exact (congrArg (fun p => (pointAt (mulReturned call) p).point) dispatch.destination.symm).trans actual

end Crypto.Ed25519.PublicKey.RISCV64
