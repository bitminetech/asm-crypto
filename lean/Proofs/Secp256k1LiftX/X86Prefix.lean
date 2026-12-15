import Proofs.Secp256k1LiftX.X86Common

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 500000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (coordinate_observations store_events storeCoordinate store_coordinate_effect)

theorem start_public {base : BitVec 64} {a b : Authority} {s t : Cpu} (left : Invocation base a s) (right : Invocation base b t)
    (same : SamePublic s t) : startTrace s = startTrace t := by

  apply parent_public prologue_checked (left.pc.trans right.pc.symm) left.dispatched.regs.live right.dispatched.regs.live
  have addr : s.regs.get .rdi = t.regs.get .rdi := same.input
  change Crypto.Poly1305.X86_64.dataEvents prologue s = Crypto.Poly1305.X86_64.dataEvents prologue t
  rw [left.prologue_events,right.prologue_events,same.stack,addr]

theorem range_public {base : BitVec 64} {a b : Authority} {s t : Cpu} (left : Invocation base a s) (right : Invocation base b t)
    (same : SamePublic s t) (aok : accepted (keyTag s)) (bok : accepted (keyTag t)) :
    rangeTrace s = rangeTrace t := by
  have x := left.dispatched.regs
  have y := right.dispatched.regs
  have p := left.tag_ok aok
  have q := right.tag_ok bok

  apply parent_public coordinate_checked (p.trans q.symm) (left.parse p).engine.regs.live (right.parse q).engine.regs.live
  unfold checkX; rw [coordinate_observations _ _ _ x.live,coordinate_observations _ _ _ y.live,
    x.input,y.input,same.input,x.pool,y.pool]

theorem stage_public {base : BitVec 64} {a b : Authority} {s t : Cpu} (left : Invocation base a s) (right : Invocation base b t)
    (same : SamePublic s t) (aok : accepted (keyTag s)) (bok : accepted (keyTag t)) :
    stageTrace (parsed s) = stageTrace (parsed t) := by
  have x := left.parse (left.tag_ok aok)
  have y := right.parse (right.tag_ok bok)
  have pc : (parsed s).rip = (parsed t).rip := by rw [x.next,y.next,same.x]
  have stack := x.engine.regs.stack.trans ((congrArg (fun w => w.locals.base) same.work_eq).trans y.engine.regs.stack.symm)

  apply parent_public store_checked pc
    (store_coordinate_effect _ _ _ x.engine.regs.live).live (store_coordinate_effect _ _ _ y.engine.regs.live).live
  change Crypto.Poly1305.X86_64.dataEvents (Crypto.P256.PointLoad.X86_64.storeAt false) _ =
    Crypto.Poly1305.X86_64.dataEvents (Crypto.P256.PointLoad.X86_64.storeAt false) _
  rw [store_events _ _ x.engine.regs.live,store_events _ _ y.engine.regs.live,stack]

end Crypto.Secp256k1.LiftX.X86_64
