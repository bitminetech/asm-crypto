import Proofs.Secp256k1Decompress.ARMFinish

import Proofs.Secp256k1LiftX.ARMNative

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)


def stepBound := LiftX.ARM64.stepBound + affineBound + 512

theorem LiftRun.bound {base : BitVec 64} {s : State} {events}
    (r : LiftRun base s events) : events.length ≤ LiftX.ARM64.stepBound := by
  obtain ⟨u,tr,_,obs,_,rfl⟩ := r
  rw [List.length_append]
  exact Nat.add_le_add obs.bound (Nat.le_of_eq (Crypto.HMACSHA256.ARM64.decodedEvents_length LiftX.ARM64.leave u))

theorem fixed_bound (s u v w z : State) :
    (liftEvents s).length + (gateTrace u).length + (affineEvents v).length +
    (serializeTrace w).length + (leaveTrace z).length ≤ 512 := by
  simp only [liftEvents, startTrace, gateTrace, affineEvents, serializeTrace, storeTrace, endTrace,
    leaveTrace, Child.events, List.length_cons, List.length_nil, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  decide +kernel

attribute [local irreducible] inputBytes LiftX.lift

structure Finished (base : BitVec 64) (s u : State) : Prop where
  before : Result base s u
  after : Returned s u (runDecoded leave u)

theorem Invocation.full {base : BitVec 64} {s : State} (c : Invocation base s) :
    ∃ u events, LinkedExecution (imagesAt base) s events (runDecoded leave u) ∧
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

end Crypto.Secp256k1.Decompress.ARM64
