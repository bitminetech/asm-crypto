import Proofs.Secp256k1LiftX.ARMReturn
import Proofs.Secp256k1LiftX.ARMPlatform

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 390000

open Crypto.ARM64.Linked (LinkedExecution)

def stepBound := bodyBound + leave.length

structure Finished (base : BitVec 64) (s u : State) : Prop where
  before : Result base s u
  after : Returned s u (runDecoded leave u)

theorem Invocation.full {base : BitVec 64} {s : State} (c : Invocation base s) :
    ∃ u events, LinkedExecution (imageAt base) s events (runDecoded leave u) ∧
      Finished base s u ∧ events.length ≤ stepBound := by
  obtain ⟨u,events,path,obs,done⟩ := c.body
  obtain ⟨run,result⟩ := c.exit_path path done
  refine ⟨u,_,path.append run,⟨done,result⟩,?_⟩
  rw [List.length_append]
  exact Nat.add_le_add obs.bound (Nat.le_of_eq (Crypto.HMACSHA256.ARM64.decodedEvents_length leave u))

theorem paired {base : BitVec 64} {s t : State}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t) :
    ∃ u v events, LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v := by
  obtain ⟨u,p,runA,obsA,x⟩ := left.body
  obtain ⟨v,q,runB,obsB,y⟩ := right.body
  have a := runA.append (left.exit_path runA x).1
  have b := runB.append (right.exit_path runB y).1
  have trace := Observed.public_trace left right same obsA obsB
  have last := leave_public left right same runA runB x y
  rw [trace,last] at a
  exact ⟨_,_,_,a,b⟩

end Crypto.Secp256k1.LiftX.ARM64
