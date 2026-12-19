import Proofs.BlsMillerLoop.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

theorem gate_public {s t : CPU} (pc : s.pc = t.pc) : gateEvents s = gateEvents t := by
  simp (config := {decide := true}) [gateEvents,squareTest,squareSkip,observations,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Instruction.step,CPU.advance,CPU.put,pc]

theorem Active.gate (h : Active start b k s)
    (pc : s.pc = start.pc + 200#64) (idx : Index i s) (hi : i ≤ 62) :
    Path start s (gateEvents s) (squareGate s) ∧ Gate start.pc i s (squareGate s) ∧
      Active start b k (squareGate s) := by
  have g := gate_effect pc idx hi
  have path : Path start s (gateEvents s) (squareGate s) :=
    .wrapper (fragment_observations gate_checked pc h.placed.wrapper ⟨rfl,rfl,trivial⟩)
  exact ⟨path,g,h.advance path g.stack⟩

theorem Active.gate_pair {other : CPU} (h : Active start b k s) (l : Active other b k t)
    (pc : s.pc = start.pc + 200#64) (otherPC : t.pc = other.pc + 200#64) (same : start.pc = other.pc)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) :
    Path start s (gateEvents s) (squareGate s) ∧ Path other t (gateEvents s) (squareGate t) ∧
    Gate start.pc i s (squareGate s) ∧ Gate other.pc i t (squareGate t) ∧
    Active start b k (squareGate s) ∧ Active other b k (squareGate t) := by
  obtain ⟨a,g,next⟩ := h.gate pc idx hi
  obtain ⟨d,f,next'⟩ := l.gate otherPC idx' hi
  have equal : gateEvents s = gateEvents t := by
    exact gate_public (by rw [pc,otherPC,same])
  rw [← equal] at d
  exact ⟨a,d,g,f,next,next'⟩

#print axioms gate_public
#print axioms Active.gate
#print axioms Active.gate_pair

end Crypto.BlsMillerLoop.RISCV64
