import Proofs.BlsMillerLoop.X86Latch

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

omit [FeatureProfile] in
theorem latch_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    latchEvents s = latchEvents t := by
  simp only [latchEvents,latch,observations]
  rw [decrement_effect _ ls,decrement_effect _ lt]
  simp [observed,Crypto.KzgBitReversal.X86_64.immediate,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,pc]

theorem Engine.latchStep (e : Engine start auth b k m s)
    (pos : s.rip = start.rip + 1275#64) (idx : Index i s) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) :
    Path start auth s (latchEvents s) (nextBit s) ∧
    Engine start auth b k m (nextBit s) ∧ Latched start.rip i s (nextBit s) ∧
    PassFrame b k (memory s) (memory (nextBit s)) ∧
    Holds b (memory (nextBit s)) v := by
  have g := latch_effect pos idx hi e.active.live (e.active.canonicalAt 1038 (by decide +kernel))
  have path : Path start auth s (latchEvents s) (nextBit s) :=
    .wrapper (scalar_observations latch_checked pos ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩ g.live e.active.placed)
  have mem : memory (nextBit s) = memory s := by unfold memory;rw [g.mem]
  have frame : PassFrame b k (memory s) (memory (nextBit s)) := by
    rw [mem];exact (Impact.refl _ _ _).passFrame
  have out := e.active.advance path g.stack g.live frame.fixed
  exact ⟨path,e.after out path g.regs frame,g,frame,by rw [mem];exact vs⟩

#print axioms latch_public
#print axioms Engine.latchStep

end Crypto.BlsMillerLoop.X86_64
