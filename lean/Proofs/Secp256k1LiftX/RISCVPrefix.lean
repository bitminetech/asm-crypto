import Proofs.Secp256k1LiftX.RISCVCommon

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 500000

open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.PointLoad.RISCV64 (observations_public store_events storeCoordinate)

theorem start_public {base : BitVec 64} {s t : CPU} (left : Invocation base s) (right : Invocation base t)
    (same : SamePublic s t) : startTrace s = startTrace t := by
  rw [startTrace,startTrace,observations_block,observations_block]
  apply observations_public prologue_checked (left.pc.trans right.pc.symm)
  have addr : s.reg 10 = t.reg 10 := same.input
  rw [left.prologue_events,right.prologue_events,same.stack,addr]

theorem range_public {base : BitVec 64} {s t : CPU} (left : Invocation base s) (right : Invocation base t)
    (same : SamePublic s t) (aok : accepted (keyTag s)) (bok : accepted (keyTag t)) :
    rangeTrace s = rangeTrace t := by
  have x := left.dispatched.regs
  have y := right.dispatched.regs
  have p := left.tag_ok aok
  have q := right.tag_ok bok
  rw [rangeTrace,rangeTrace,observations_block,observations_block]
  apply observations_public coordinate_checked (p.trans q.symm)
  rw [range_events,range_events,
    x.input,y.input,same.input,x.pool,y.pool]

theorem stage_public {base : BitVec 64} {s t : CPU} (left : Invocation base s) (right : Invocation base t)
    (same : SamePublic s t) (aok : accepted (keyTag s)) (bok : accepted (keyTag t)) :
    stageTrace (parsed s) = stageTrace (parsed t) := by
  have x := left.parse (left.tag_ok aok)
  have y := right.parse (right.tag_ok bok)
  have pc : (parsed s).pc = (parsed t).pc := by rw [x.next,y.next,same.x]
  have stack := x.engine.regs.stack.trans ((congrArg (fun w => w.locals.base) same.work_eq).trans y.engine.regs.stack.symm)
  rw [stageTrace,stageTrace,observations_block,observations_block]
  apply observations_public store_checked pc
  change Crypto.Poly1305.RISCV64.dataEvents (Crypto.P256.PointLoad.RISCV64.storeAt false) _ =
    Crypto.Poly1305.RISCV64.dataEvents (Crypto.P256.PointLoad.RISCV64.storeAt false) _
  rw [store_events,store_events,stack]

end Crypto.Secp256k1.LiftX.RISCV64
