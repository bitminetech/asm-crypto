import Proofs.Secp256k1LiftX.RISCVReturn
import Proofs.Secp256k1LiftX.RISCVPlatform

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 390000

open Crypto.RISCV64.Linked (Replay)

def stepBound := bodyBound + leave.length

structure Finished (base : BitVec 64) (s u : CPU) : Prop where
  before : Result base s u
  after : Returned s u (execute leave u)

theorem Invocation.full {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    ∃ u events, Replay (imagesAt base) s events (execute leave u) ∧
      Finished base s u ∧ events.length ≤ stepBound := by
  obtain ⟨u,events,path,obs,done⟩ := c.body
  obtain ⟨run,result⟩ := c.exit_path path done
  refine ⟨u,_,path.append run,⟨done,result⟩,?_⟩
  rw [List.length_append]
  exact Nat.add_le_add obs.bound (Nat.le_of_eq (blockTrace_length leave u))

theorem paired {base : BitVec 64} {s t : CPU}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t) :
    ∃ u v events, Replay (imagesAt base) s events u ∧ Replay (imagesAt base) t events v := by
  obtain ⟨u,p,runA,obsA,x⟩ := left.body
  obtain ⟨v,q,runB,obsB,y⟩ := right.body
  have a := runA.append (left.exit_path runA x).1
  have b := runB.append (right.exit_path runB y).1
  have trace := Observed.public_trace left right same obsA obsB
  have last := leave_public left right same runA runB x y
  rw [trace,last] at a
  exact ⟨_,_,_,a,b⟩

end Crypto.Secp256k1.LiftX.RISCV64
