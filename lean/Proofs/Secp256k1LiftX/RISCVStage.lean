import Proofs.Secp256k1LiftX.RISCVRangePath
import Proofs.Secp256k1LiftX.RISCVInitRun
import Proofs.P256PointLoad.RISCVParsing

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 650000

open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.PointLoad.RISCV64 (storeCoordinate store_coordinate_effect store_events)
open Crypto.Poly1305.RISCV64 (data_grants_of_events DataGrants)

theorem stage_checked : checkedBlock 426 (storeCoordinate 0) = true := by decide +kernel

def stageTrace (s : CPU) := blockTrace (storeCoordinate 0) s

theorem Invocation.stage_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace}
    (path : Replay (imagesAt base) s trace u) (d : Parsed base s u) (small : keyX s < prime) :
    let v := execute (storeCoordinate 0) u
    Replay (imagesAt base) u (stageTrace u) v ∧ Engine base s v (staged (keyX s)) ∧
      v.pc = base + BitVec.ofNat 64 (argumentOffset 0) := by
  have site : u.pc = base + 426#64 := by rw [d.next,if_pos small]
  have r := d.engine.regs
  have address : u.reg 2 + 0#64 = ((work s).slot .localX).base := by rw [r.stack]; rfl
  have fx := store_coordinate_effect u 0
  have grants : DataGrants (storeCoordinate 0) u := by
    apply data_grants_of_events
    change ∀ e ∈ Crypto.Poly1305.RISCV64.dataEvents (Crypto.P256.PointLoad.RISCV64.storeAt false) u, _
    rw [store_events]
    intro event member
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp member
    have bound : ∀ k ∈ ([0,8,16,24] : List Nat), k % 8 = 0 ∧ k + 8 ≤ 192 := by decide +kernel
    change (Crypto.RISCV64.Access.write (u.reg 2 + 0#64 + BitVec.ofNat 64 i) .double).permitted u.mem = true
    rw [BitVec.add_zero]
    exact c.local_write path r.stack i (bound i inside).1 (bound i inside).2
  refine ⟨c.block path stage_checked site grants,?_,?_⟩
  · have regs : Registers base s (execute (storeCoordinate 0) u) := by
      constructor <;> unfold CPU.reg <;> rw [fx.registers]
      · exact r.stack
      · exact r.input
      · exact r.output
      · exact r.pool
      · exact r.tag
    refine c.store_slot d.engine regs .localX _ _ small d.value ?_
    rw [fx.memory,← address]
    rfl
  · rw [fx.pc,site,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.RISCV64
