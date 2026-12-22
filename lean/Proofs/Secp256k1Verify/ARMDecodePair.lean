import Proofs.Secp256k1Verify.ARMDecodeStart

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)

structure Decoded (base : BitVec 64) (s : State) (events : List Crypto.ARM64.Imported.InstructionObservation) (t : State) : Prop where
  start : DecodeStart base s
  run : LinkedExecution (LiftX.ARM64.imageAt (liftBase base)) (liftStart s) events t
  finish : ∃ u, LiftX.ARM64.Result (liftBase base) (liftStart s) u ∧ LiftX.ARM64.Returned (liftStart s) u t
  cost : events.length ≤ LiftX.ARM64.stepBound

attribute [local irreducible] liftStart entrance initialKey
variable {base s t}

theorem DecodeStart.paired (h : DecodeStart base s) (g : DecodeStart base t)
    (stack : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (key : initialKey s = initialKey t) :
    ∃ u v tr, Decoded base s tr u ∧ Decoded base t tr v := by
  have same := h.public g stack input key
  obtain ⟨u,p,runA,obsA,f⟩ := h.child.body
  obtain ⟨v,q,runB,obsB,j⟩ := g.child.body
  obtain ⟨endA,retA⟩ := h.child.exit_path runA f
  obtain ⟨endB,retB⟩ := g.child.exit_path runB j
  have trace := LiftX.ARM64.Observed.public_trace h.child g.child same obsA obsB
  have last := LiftX.ARM64.leave_public h.child g.child same runA runB f j
  refine ⟨_,runDecoded LiftX.ARM64.leave v,_,⟨h,runA.append endA,⟨u,f,retA⟩,?_⟩,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add obsA.bound (Nat.le_of_eq (Crypto.HMACSHA256.ARM64.decodedEvents_length LiftX.ARM64.leave u))
  · rw [trace,last]
    refine ⟨g,runB.append endB,⟨v,j,retB⟩,?_⟩
    rw [List.length_append]
    exact Nat.add_le_add obsB.bound (Nat.le_of_eq (Crypto.HMACSHA256.ARM64.decodedEvents_length LiftX.ARM64.leave v))

end Crypto.Secp256k1.Verify.ARM64
