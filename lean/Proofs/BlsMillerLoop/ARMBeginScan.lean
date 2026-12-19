import Proofs.BlsMillerLoop.ARMRestart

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
open Crypto.BlsFp12Conjugate.ARM64 (move)

theorem Engine.beginScan (e : Engine base b k m s)
    (pos : s.pc = base + BitVec.ofNat 64 (passStart add))
    (val : Holds b (memory s) v) :
    Path base s (restartEvents s) (restart s) ∧
    Scan base b k m add [] v.rows v.acc (restart s) ∧ InPass s (restart s) ∧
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
  have path : Path base s (restartEvents s) (restart s) :=
    fragment_exact a.placed (restart_checked add) pos (r.live.trans a.live)
  have active := a.advance path r.stack (r.live.trans a.live)
  refine ⟨path,⟨e.after active path r.regs.fixed frame,r.row,?_,?_⟩,r.regs,frame⟩
  · rw [r.pc,pos,scanPC,List.length_nil,if_pos a.access.frame.buffers.nonempty,BitVec.add_assoc]
    cases add <;> rfl
  · exact effect.holds a.fits own a.access.frame val

#print axioms Engine.beginScan

end Crypto.BlsMillerLoop.ARM64
