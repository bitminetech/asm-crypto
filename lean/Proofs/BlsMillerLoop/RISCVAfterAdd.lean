import Proofs.BlsMillerLoop.RISCVChoose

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

def afterAdd (s : CPU) := didAdd.step s

theorem Engine.afterAdd (a : Engine start b k m s) (pos : s.pc = start.pc + 330#64)
    (mode : Mode true s) (val : Holds b (memory s) v) :
    Path start s [[.fetch (start.pc + 330#64) 4]] (RISCV64.afterAdd s) ∧
    Engine start b k m (RISCV64.afterAdd s) ∧ InPass s (RISCV64.afterAdd s) ∧
    PassFrame b k (memory s) (memory (RISCV64.afterAdd s)) ∧
    (RISCV64.afterAdd s).pc = start.pc + 346#64 ∧ Holds b (memory (RISCV64.afterAdd s)) v := by
  have path : Path start s [[.fetch (start.pc + 330#64) 4]] (RISCV64.afterAdd s) := by
    rw [← pos]
    exact .wrapper (fragment_observations decision_checked.1 pos a.active.placed.wrapper ⟨rfl,trivial⟩)
  have shape : RISCV64.afterAdd s = {s with pc := s.pc + 16#64} := skip_add s mode
  have kept : InPass s (RISCV64.afterAdd s) := by rw [shape];constructor <;> rfl
  have frame : PassFrame b k (memory s) (memory (RISCV64.afterAdd s)) := by
    rw [shape];exact (Impact.refl b k (memory s)).passFrame
  have active := a.active.advance path (by rw [shape];rfl)
  refine ⟨path,a.after active path kept.fixed frame,kept,frame,?_,by rw [shape];exact val⟩
  rw [shape];simp [pos,BitVec.add_assoc]

#print axioms Engine.afterAdd

end Crypto.BlsMillerLoop.RISCV64
