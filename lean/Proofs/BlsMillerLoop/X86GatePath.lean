import Proofs.BlsMillerLoop.X86Gate

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

omit [FeatureProfile] in
theorem gate_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    gateEvents s = gateEvents t := by
  simp only [gateEvents,squareTest,squareSkip,observations,Crypto.KzgBitReversal.X86_64.immediate]
  rw [step_cmp_reg_imm _ _ _ ls,step_cmp_reg_imm _ _ _ lt]
  simp [observed,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,pc]

theorem Active.gate (h : Active start auth b k s)
    (pc : s.rip = start.rip + 1038#64) (idx : Index i s) (hi : i ≤ 62)
    (safe : canonical (start.rip + 1079#64) = true) :
    Path start auth s (gateEvents s) (squareGate s) ∧ Gate start.rip i s (squareGate s) ∧
      Active start auth b k (squareGate s) := by
  have g := gate_effect pc idx hi h.live safe
  have path : Path start auth s (gateEvents s) (squareGate s) :=
    .wrapper (scalar_observations gate_checked pc ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩ g.live h.placed)
  exact ⟨path,g,h.advance path g.stack g.live (by unfold memory;rw [g.mem];exact Preserves.refl _ _ _)⟩

theorem Active.gate_pair {other : Cpu} {auth' : Authority} (h : Active start auth b k s) (l : Active other auth' b k t)
    (pc : s.rip = start.rip + 1038#64) (otherPC : t.rip = other.rip + 1038#64) (same : start.rip = other.rip)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62)
    (safe : canonical (start.rip + 1079#64) = true) :
    Path start auth s (gateEvents s) (squareGate s) ∧ Path other auth' t (gateEvents s) (squareGate t) ∧
    Gate start.rip i s (squareGate s) ∧ Gate other.rip i t (squareGate t) ∧
    Active start auth b k (squareGate s) ∧ Active other auth' b k (squareGate t) := by
  obtain ⟨a,g,next⟩ := h.gate pc idx hi safe
  obtain ⟨d,f,next'⟩ := l.gate otherPC idx' hi (by rw [← same];exact safe)
  have equal : gateEvents s = gateEvents t := by
    exact gate_public (by rw [pc,otherPC,same]) h.live l.live
  rw [← equal] at d
  exact ⟨a,d,g,f,next,next'⟩

#print axioms gate_public
#print axioms Active.gate
#print axioms Active.gate_pair

end Crypto.BlsMillerLoop.X86_64
