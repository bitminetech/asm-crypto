import Proofs.Secp256k1ECDH.RISCVMulInvocation
import Proofs.Secp256k1ECDH.RISCVPeerPoint
import Proofs.Secp256k1PointMul.RISCVNative

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Secp256k1.PointAdd.RISCV64 (pointAt residues)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 19000
set_option maxHeartbeats 950000

theorem mul_uses_peer {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) :
    pointAt (mulEntered s) (PointMul.RISCV64.input (mulEntered s)).base = residues (peerPoint s) := by
  obtain ⟨_, _, inputArea, _⟩ := mulCallRegions c yes
  rw [inputArea]
  unfold pointAt
  rw [(mul_entered c yes).memory]
  exact prepared_peer c

theorem mul_uses_scalar {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) :
    (readLimbs (mulEntered s).mem (PointMul.RISCV64.exponent (mulEntered s)).base).value = inputValue s := by
  have child := mul_entered c yes
  unfold PointMul.RISCV64.exponent
  change (readLimbs (mulEntered s).mem ((mulEntered s).reg 11#5)).value = _
  rw [child.memory, child.scalar]
  exact prepared_scalar c yes

theorem run_mul {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) :
    ∃ out events,
      Replay (imagesAt base) (mulEntered s) events out ∧
      PointMul.RISCV64.Result (mulEntered s) out (PointMul.reference (inputValue s) (peerPoint s)) ∧
      events.length ≤ PointMul.RISCV64.instructionBound := by
  obtain ⟨mid, events, ran, result, rounds, _⟩ :=
    PointMul.RISCV64.execute_native (mul_child_invocation c yes) (peerPoint s) (mul_uses_peer c yes)
  rw [mul_uses_scalar c yes] at result
  exact ⟨_, _, embed_mul ran, result, PointMul.RISCV64.native_bound rounds⟩

end Crypto.Secp256k1.ECDH.RISCV64
