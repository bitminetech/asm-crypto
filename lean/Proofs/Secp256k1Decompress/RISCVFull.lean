import Proofs.Secp256k1Decompress.RISCVFinish

import Proofs.Secp256k1LiftX.RISCVNative

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)


theorem extended_length (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    (Crypto.X25519.Invert.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact congrArg Nat.succ (ih (op.step s))

def stepBound := LiftX.RISCV64.stepBound + affineBound + 512

theorem LiftRun.bound {base : BitVec 64} {s : CPU} {events}
    (r : LiftRun base s events) : events.length ≤ LiftX.RISCV64.stepBound := by
  obtain ⟨u,tr,_,obs,_,rfl⟩ := r
  rw [List.length_append]
  exact Nat.add_le_add obs.bound (Nat.le_of_eq (LiftX.RISCV64.blockTrace_length LiftX.RISCV64.leave u))

theorem fixed_bound (s u v w z : CPU) :
    (liftEvents s).length + (gateTrace u).length + (affineEvents v).length +
    (serializeTrace w).length + (leaveTrace z).length ≤ 512 := by
  simp only [liftEvents, startTrace, gateTrace, affineEvents, serializeTrace, storeTrace, endTrace,
    leaveTrace, List.length_append, blockTrace_length, extended_length]
  decide +kernel

attribute [local irreducible] inputBytes LiftX.lift

structure Finished (base : BitVec 64) (s u : CPU) : Prop where
  before : Result base s u
  after : Returned s u (execute leave u)

theorem Invocation.full {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    ∃ u events, Replay (imagesAt base) s events (execute leave u) ∧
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

end Crypto.Secp256k1.Decompress.RISCV64
