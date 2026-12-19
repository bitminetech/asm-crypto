import Proofs.BlsMillerLoop.RISCVDecision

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

theorem decision_events (s : CPU) (mode : Mode false s) :
    decisionEvents s = [[.fetch s.pc 4],[.fetch (s.pc+4#64) 4],
      [.fetch (s.pc+8#64) 4],[.fetch (s.pc+12#64) 4]] := by
  change observations [didAdd,shift,mask,branchAdd] s = _
  rw [observations,decision_first mode]
  simp (config := {decide := true}) [observations,Op.step,shift,mask,branchAdd,didAdd,scalar,
    Crypto.Poly1305.RISCV64.scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Instruction.step,CPU.advance,CPU.put,BitVec.add_assoc]

theorem Engine.choose (e : Engine start b k m s)
    (pos : s.pc = start.pc + 330#64) (idx : Index i s) (hi : i ≤ 62)
    (vs : Holds b (memory s) v) (mode : Mode false s) :
    Path start s (decisionEvents s) (decision s) ∧
    Engine start b k m (decision s) ∧ Decision start.pc i s (decision s) ∧
    PassFrame b k (memory s) (memory (decision s)) ∧
    Holds b (memory (decision s)) v := by
  have effect := decision_effect pos idx hi mode
  have path := decision_replay e.active pos mode
  have mem : memory (decision s) = memory s := by unfold memory;rw [effect.mem]
  have frame : PassFrame b k (memory s) (memory (decision s)) := by
    rw [mem];exact (Impact.refl _ _ _).passFrame
  have out := e.active.advance path effect.stack
  exact ⟨path,e.after out path effect.regs frame,effect,frame,by rw [mem];exact vs⟩

#print axioms decision_events
#print axioms Engine.choose

end Crypto.BlsMillerLoop.RISCV64
