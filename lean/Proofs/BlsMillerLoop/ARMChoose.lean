import Proofs.BlsMillerLoop.ARMDecision

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem Engine.choose (e : Engine base b k m s)
    (pos : s.pc = base + 528#64) (idx : Index i s) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) :
    Path base s (decisionEvents s) (decision s) ∧
    Engine base b k m (decision s) ∧ Decision base i s (decision s) ∧
    PassFrame b k (memory s) (memory (decision s)) ∧
    Holds b (memory (decision s)) v := by
  have effect := decision_effect pos idx hi
  have path := decision_replay e.active pos effect
  have mem : memory (decision s) = memory s := by unfold memory;rw [effect.mem]
  have frame : PassFrame b k (memory s) (memory (decision s)) := by
    rw [mem];exact (Impact.refl _ _ _).passFrame
  have out := e.active.advance path effect.stack (effect.live.trans e.active.live)
  exact ⟨path,e.after out path effect.regs frame,effect,frame,by rw [mem];exact vs⟩

#print axioms Engine.choose

end Crypto.BlsMillerLoop.ARM64
