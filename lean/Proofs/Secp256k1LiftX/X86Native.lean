import Proofs.Secp256k1LiftX.X86Return

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 390000

open Crypto.X86_64.Linked (LinkedReplay)

def stepBound := bodyBound + leave.length

structure Finished (base : BitVec 64) (s u : Cpu) : Prop where
  before : Result base s u
  after : Returned s u (execute leave u)

theorem Invocation.full {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    ∃ u events, LinkedReplay (family base) a s events (execute leave u) ∧
      Finished base s u ∧ events.length ≤ stepBound := by
  obtain ⟨u,events,path,obs,done⟩ := c.body
  obtain ⟨run,result⟩ := c.exit_path path done
  refine ⟨u,_,path.append run,⟨done,result⟩,?_⟩
  rw [List.length_append]
  exact Nat.add_le_add obs.bound (Nat.le_of_eq (parent_trace_length leave u))

theorem paired {base : BitVec 64} {a b : Authority} {s t : Cpu}
    (left : Invocation base a s) (right : Invocation base b t) (same : SamePublic s t) :
    ∃ u v events, LinkedReplay (family base) a s events u ∧ LinkedReplay (family base) b t events v := by
  obtain ⟨u,p,runA,obsA,x⟩ := left.body
  obtain ⟨v,q,runB,obsB,y⟩ := right.body
  have a := runA.append (left.exit_path runA x).1
  have b := runB.append (right.exit_path runB y).1
  have trace := Observed.public_trace left right same obsA obsB
  have last := leave_public left right same runA runB x y
  rw [trace,last] at a
  exact ⟨_,_,_,a,b⟩

end Crypto.Secp256k1.LiftX.X86_64
