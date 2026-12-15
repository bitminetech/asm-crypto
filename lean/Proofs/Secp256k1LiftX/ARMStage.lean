import Proofs.Secp256k1LiftX.ARMRangePath
import Proofs.Secp256k1LiftX.ARMInitRun

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 650000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.PointLoad.ARM64 (storeCoordinate store_effect slotsWritable)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.Secp256k1.ModPow.ARM64 (writable_block)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def stageTrace (s : State) := decodedEvents (storeCoordinate 0) s

theorem Invocation.stage_path {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace}
    (path : LinkedExecution (imageAt base) s trace u) (d : Parsed base s u) (small : keyX s < prime) :
    let v := runDecoded (storeCoordinate 0) u
    LinkedExecution (imageAt base) u (stageTrace u) v ∧ Engine base s v (staged (keyX s)) ∧
      v.pc = base + BitVec.ofNat 64 (argumentOffset 0) := by
  have site : u.pc = base + 120#64 := by rw [d.next,if_pos small]
  have r := d.engine.regs
  have address : u.sp + 0#64 = ((work s).slot .localX).base := by rw [r.stack]; rfl

  have g := retains_writable path _ (c.write_slot .localX)
  have w : WriteBlock u.mem (u.sp + 0#64) := by
    rw [address]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      writable_block _ _ 0 g.valid g.write (by change 0 + 32 ≤ 32; decide)
  have fx := store_effect u 0 ⟨w.first,w.second,w.third,w.fourth⟩
  have live := fx.running.trans r.live
  refine ⟨c.block path store_checked site live,?_,?_⟩
  · refine c.store_slot d.engine ⟨fx.stack.trans r.stack,fx.input.trans r.input,fx.output.trans r.output,
      fx.pool.trans r.pool,(store_tag u).trans r.tag,live⟩ .localX _ _ small d.value ?_
    rw [fx.memory,← address]
    rfl
  · rw [fx.pc,site,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.ARM64
