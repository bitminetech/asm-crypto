import Proofs.BlsMillerLoop.RISCVRestart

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

theorem Engine.beginScan (e : Engine start b k m s)
    (pos : s.pc = start.pc + BitVec.ofNat 64 (passStart add))
    (val : Holds b (memory s) v) (mode : Mode add s) :
    Path start s (restartEvents s) (restart s) ∧
    Scan start b k m add [] v.rows v.acc (restart s) ∧ InPass s (restart s) ∧
    PassFrame b k (memory s) (memory (restart s)) := by
  have a := e.active
  have r := restart_effect e.args
  have layout := a.layout
  have own : k.link ≤ k.own := by omega
  have effect : CounterWrite k (memory s) (memory (restart s)) := by
    unfold memory
    rw [r.mem]
    exact fun _ _ => rfl
  have frame := effect.passFrame b a.fits own
  have path : Path start s (restartEvents s) (restart s) :=
    .wrapper (fragment_observations (restart_checked add) pos a.placed.wrapper ⟨rfl,rfl,trivial⟩)
  have active := a.advance path r.stack
  refine ⟨path,⟨e.after active path r.regs.fixed frame,r.row,?_,?_,r.regs.s25.trans mode⟩,r.regs,frame⟩
  · rw [r.pc,pos,scanPC,List.length_nil,if_pos a.access.frame.buffers.nonempty,BitVec.add_assoc]
    cases add <;> rfl
  · exact effect.holds a.fits own a.access.frame val

#print axioms Engine.beginScan

end Crypto.BlsMillerLoop.RISCV64
