import Proofs.Secp256k1Decompress.X86Children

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


theorem lift_public {base : BitVec 64} {a b : Authority} {s t : Cpu}
    (left : Invocation base a s) (right : Invocation base b t) (same : SamePublic s t) : liftEvents s = liftEvents t := by

  have start : startTrace s = startTrace t := by
    apply parent_public (by decide +kernel) (left.pc.trans right.pc.symm) left.dispatched.live right.dispatched.live
    rw [left.prologue_events,right.prologue_events,same.stack]
  have eq : (dispatch s).regs.get .rsp = (dispatch t).regs.get .rsp := by
    rw [left.dispatched.stack,right.dispatched.stack,left.saved.stack,right.saved.stack,same.local_eq]
  unfold liftEvents
  rw [start]
  simp only [Child.events,Child.prepared,Child.arguments,parentTrace,List.foldl_nil,execute,left.lift_position,right.lift_position,eq]

theorem gate_public {base : BitVec 64} {s t u v : Cpu} (same : SamePublic s t)
    (x : AfterLift base s u) (y : AfterLift base t v) : gateTrace u = gateTrace v := by

  simp only [gateTrace,gateCode,parentTrace,peer_test u x.live,peer_test v y.live,peerTested,x.pc,y.pc]
  rfl

theorem edge_public {base : BitVec 64} {s t u v : Cpu} {q : PointMul.Point} (same : SamePublic s t)
    (x : Tested base s u) (y : Tested base t v)
    (ok : LiftX.lift (inputBytes s) = some q) (yes : LiftX.lift (inputBytes t) = some q) :
    affineEvents u = affineEvents v := by

  have stack := x.stack.trans (same.local_eq.trans y.stack.symm)
  have pc := (x.accept ok).1.trans (y.accept yes).1.symm

  have a := Child.affine.args (base := base) (s := u) (x.accept ok).1 x.live
  have b := Child.affine.args (base := base) (s := v) (y.accept yes).1 y.live
  have args : parentTrace Child.affine.arguments u = parentTrace Child.affine.arguments v := by
    apply parent_public (by decide +kernel) pc a.live b.live
    rfl
  rw [affineEvents,affineEvents,Child.events,Child.events,args,a.pc,b.pc,stack]

end Crypto.Secp256k1.Decompress.X86_64
