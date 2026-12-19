import Proofs.BlsMillerLoop.RISCVLatch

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
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem replay_latch (h : Active start b k s) (pos : s.pc = start.pc + 346#64)
    (idx : Index i s) (hi : i ≤ 62) : Path start s (latchEvents i s) (nextBit i s) := by
  have front := fragment_observations latch_checked.1 pos h.placed.wrapper ⟨rfl,rfl,trivial⟩
  by_cases last : i = 0
  · rw [latchEvents,nextBit,if_pos last,if_pos last,List.append_nil]
    exact .wrapper front
  · have p : (lowerBits s).pc = start.pc + BitVec.ofNat 64 352 := by
      rw [lower_shape idx hi];simp [last,pos,BitVec.add_assoc]
    have back := fragment_observations latch_checked.2 p
      (front.keeps_placement h.placed.wrapper) ⟨rfl,trivial⟩
    rw [latchEvents,nextBit,if_neg last,if_neg last]
    exact .wrapper (front.append back)

theorem latch_trace (idx : Index i s) (hi : i ≤ 62) :
    latchEvents i s = [[.fetch s.pc 2],[.fetch (s.pc+2#64) 4]] ++
      if i = 0 then [] else [[.fetch (s.pc+6#64) 2]] := by
  rw [latchEvents,lower_shape idx hi]
  by_cases last : i = 0 <;>
    simp [last,observations,Op.step,Op.accesses,lower,stop,repeatBit,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Instruction.step,CPU.advance,CPU.put,Crypto.HMACSHA256.RISCV64.Op.width]

theorem Engine.latchStep (e : Engine start b k m s)
    (pos : s.pc = start.pc + 346#64) (idx : Index i s) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) :
    Path start s (latchEvents i s) (nextBit i s) ∧
    Engine start b k m (nextBit i s) ∧ Latched start.pc i s (nextBit i s) ∧
    PassFrame b k (memory s) (memory (nextBit i s)) ∧
    Holds b (memory (nextBit i s)) v := by
  have g := latch_effect pos idx hi
  have path : Path start s (latchEvents i s) (nextBit i s) :=
    replay_latch e.active pos idx hi
  have mem : memory (nextBit i s) = memory s := by unfold memory;rw [g.mem]
  have frame : PassFrame b k (memory s) (memory (nextBit i s)) := by
    rw [mem];exact (Impact.refl _ _ _).passFrame
  have out := e.active.advance path g.stack
  exact ⟨path,e.after out path g.regs frame,g,frame,by rw [mem];exact vs⟩

#print axioms replay_latch
#print axioms latch_trace
#print axioms Engine.latchStep

end Crypto.BlsMillerLoop.RISCV64
