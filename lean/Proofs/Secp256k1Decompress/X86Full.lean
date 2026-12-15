import Proofs.Secp256k1Decompress.X86Finish

import Proofs.Secp256k1LiftX.X86Native

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)


def stepBound := LiftX.X86_64.stepBound + affineBound + 512

theorem LiftRun.bound {base : BitVec 64} {a : Authority} {s : Cpu} {events}
    (r : LiftRun base a s events) : events.length ≤ LiftX.X86_64.stepBound := by
  obtain ⟨u,tr,_,obs,_,rfl⟩ := r
  rw [List.length_append]
  exact Nat.add_le_add obs.bound (Nat.le_of_eq (LiftX.X86_64.parent_trace_length LiftX.X86_64.leave u))

theorem fixed_bound (s u v w z : Cpu) :
    (liftEvents s).length + (gateTrace u).length + (affineEvents v).length +
    (serializeTrace w).length + (leaveTrace z).length ≤ 512 := by
  simp only [liftEvents, startTrace, gateTrace, affineEvents, serializeTrace, storeTrace, endTrace,
    leaveTrace, Child.events, List.length_cons, List.length_nil, List.length_append, parent_trace_length]
  decide +kernel

attribute [local irreducible] inputBytes LiftX.lift

structure Finished (base : BitVec 64) (s u : Cpu) : Prop where
  before : Result base s u
  after : Returned s u (execute leave u)

theorem Invocation.full {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    ∃ u events, LinkedReplay (family base) a s events (execute leave u) ∧
      Finished base s u ∧ events.length ≤ stepBound := by

  obtain ⟨u,tr,path,obs,r⟩ := c.run_lift
  have h := obs.bound
  obtain ⟨step,d⟩ := c.test_lift path r
  have front := path.append step
  cases ok : LiftX.lift (inputBytes s) with
  | none =>
    have bad := c.rejected d ok
    obtain ⟨last,ret⟩ := c.exit_path front bad
    refine ⟨_,_,front.append last,⟨bad,ret⟩,?_⟩
    have k := fixed_bound s u (tested u) u (tested u)
    simp only [List.length_append,stepBound]
    omega
  | some q =>
    obtain ⟨v,a,p,x,b⟩ := c.convert front d ok
    have mid := front.append p
    obtain ⟨write,result⟩ := c.write_output mid ok x
    have endPath := mid.append write
    obtain ⟨last,ret⟩ := c.exit_path endPath result
    refine ⟨_,_,endPath.append last,⟨result,ret⟩,?_⟩
    have k := fixed_bound s u (tested u) v (serialized v)
    simp only [List.length_append,stepBound]
    omega

end Crypto.Secp256k1.Decompress.X86_64
