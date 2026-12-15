import Proofs.Secp256k1Decompress.RISCVChildren

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 480000

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)


theorem lift_public {base : BitVec 64} {s t : CPU}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t) : liftEvents s = liftEvents t := by

  have start : startTrace s = startTrace t := by
    rw [startTrace,startTrace,observations_block,observations_block]
    have check : Crypto.Poly1305.RISCV64.checkFragment DecompressImage.RISCV64.instructions 0 prologue = true :=
      by decide +kernel
    apply Crypto.P256.PointLoad.RISCV64.observations_public check (left.pc.trans right.pc.symm)
    rw [left.prologue_events,right.prologue_events,same.stack]
  rw [liftEvents,liftEvents,start]
  have h (u : CPU) : blockTrace Child.lift.ops u = [[.fetch u.pc 4]] := rfl
  rw [h,h,left.lift_position,right.lift_position]

theorem gate_public {base : BitVec 64} {s t u v : CPU} (same : SamePublic s t)
    (x : AfterLift base s u) (y : AfterLift base t v) : gateTrace u = gateTrace v := by
  have h (w : CPU) : gateTrace w = [[.fetch w.pc 4]] := rfl
  rw [h,h,x.pc,y.pc]

theorem edge_public {base : BitVec 64} {s t u v : CPU} {q : PointMul.Point} (same : SamePublic s t)
    (x : Tested base s u) (y : Tested base t v)
    (ok : LiftX.lift (inputBytes s) = some q) (yes : LiftX.lift (inputBytes t) = some q) :
    affineEvents u = affineEvents v := by
  have h (w : CPU) : affineEvents w =
      [[.fetch w.pc 2], [.fetch (w.pc + 2#64) 2], [.fetch (w.pc + 2#64 + 2#64) 4]] := rfl
  rw [h,h,(x.accept ok).1,(y.accept yes).1]

end Crypto.Secp256k1.Decompress.RISCV64
