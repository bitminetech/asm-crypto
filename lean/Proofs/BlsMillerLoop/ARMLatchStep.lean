import Proofs.BlsMillerLoop.ARMLatch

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

theorem latch_trace (s : Arm64.State) :
    latchEvents s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+4#64,(nextBit s).pc,s.sp,(nextBit s).sp,[]⟩] := rfl

theorem replay_latch (h : Active base b k s) (pos : s.pc = base + 620#64)
    (g : Latched base i s (nextBit s)) : Path base s (latchEvents s) (nextBit s) := by
  let t := execute finishBit s
  have live : t.status = .Running := h.live
  have front := fragment_exact h.placed latch_checked.1 pos live
  have next : t.pc = base + BitVec.ofNat 64 624 := by
    change s.pc + 4#64 = _
    rw [pos,BitVec.add_assoc];rfl
  have back := wrapper_step next (by decide) live (front.keeps_code h.placed)
    latch_checked.2 (.localStep (by decide)) (g.live.trans h.live)
  exact front.append back

theorem Engine.latchStep (e : Engine base b k m s)
    (pos : s.pc = base + 620#64) (idx : Index i s) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) :
    Path base s (latchEvents s) (nextBit s) ∧
    Engine base b k m (nextBit s) ∧ Latched base i s (nextBit s) ∧
    PassFrame b k (memory s) (memory (nextBit s)) ∧
    Holds b (memory (nextBit s)) v := by
  have g := latch_effect pos idx hi
  have path : Path base s (latchEvents s) (nextBit s) :=
    replay_latch e.active pos g
  have mem : memory (nextBit s) = memory s := by unfold memory;rw [g.mem]
  have frame : PassFrame b k (memory s) (memory (nextBit s)) := by
    rw [mem];exact (Impact.refl _ _ _).passFrame
  have out := e.active.advance path g.stack (g.live.trans e.active.live)
  exact ⟨path,e.after out path g.regs frame,g,frame,by rw [mem];exact vs⟩

#print axioms latch_trace
#print axioms replay_latch
#print axioms Engine.latchStep

end Crypto.BlsMillerLoop.ARM64
