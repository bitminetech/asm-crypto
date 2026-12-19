import Proofs.BlsMillerLoop.ARMGate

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
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

theorem gate_trace (s : Arm64.State) :
    gateEvents s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+4#64,(squareGate s).pc,s.sp,(squareGate s).sp,[]⟩] := rfl

theorem gate_replay (h : Active base b k s) (pc : s.pc = base + 404#64)
    (g : Gate base i s (squareGate s)) :
    Path base s (gateEvents s) (squareGate s) := by
  let t := execute squareTest s
  have live : t.status = .Running := h.live
  have front := fragment_exact h.placed gate_checked.1 pc live
  have next : t.pc = base + BitVec.ofNat 64 408 := by
    change s.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have back := wrapper_step next (by decide) live (front.keeps_code h.placed)
    gate_checked.2 (.localStep (by decide)) (g.live.trans h.live)
  exact front.append back

theorem Active.gate (h : Active base b k s)
    (pc : s.pc = base + 404#64) (idx : Index i s) (hi : i ≤ 62) :
    Path base s (gateEvents s) (squareGate s) ∧ Gate base i s (squareGate s) ∧
      Active base b k (squareGate s) := by
  have g := gate_effect pc idx hi
  have path : Path base s (gateEvents s) (squareGate s) :=
    gate_replay h pc g
  exact ⟨path,g,h.advance path g.stack (g.live.trans h.live)⟩

theorem Active.gate_pair (h : Active base b k s) (l : Active base b k t)
    (pc : s.pc = base + 404#64) (otherPC : t.pc = base + 404#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62) :
    Path base s (gateEvents s) (squareGate s) ∧ Path base t (gateEvents s) (squareGate t) ∧
    Gate base i s (squareGate s) ∧ Gate base i t (squareGate t) ∧
    Active base b k (squareGate s) ∧ Active base b k (squareGate t) := by
  obtain ⟨a,g,next⟩ := h.gate pc idx hi
  obtain ⟨d,f,next'⟩ := l.gate otherPC idx' hi
  have equal : gateEvents s = gateEvents t := by
    rw [gate_trace,gate_trace t,pc,otherPC,g.pc,f.pc,g.stack,f.stack,h.top,l.top]
  rw [← equal] at d
  exact ⟨a,d,g,f,next,next'⟩

#print axioms gate_trace
#print axioms gate_replay
#print axioms Active.gate
#print axioms Active.gate_pair

end Crypto.BlsMillerLoop.ARM64
