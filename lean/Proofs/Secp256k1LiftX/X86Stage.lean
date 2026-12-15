import Proofs.Secp256k1LiftX.X86RangePath
import Proofs.Secp256k1LiftX.X86InitRun
import Proofs.P256PointLoad.X86Parsing

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 650000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (storeCoordinate store_coordinate_effect store_events)
open Crypto.Poly1305.X86_64 (data_grants_of_events DataGrants)

def stageTrace (s : Cpu) := parentTrace (storeCoordinate 0 4) s

theorem Invocation.stage_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace}
    (path : LinkedReplay (family base) a s trace u) (d : Parsed base s u) (small : keyX s < prime) :
    let v := execute (storeCoordinate 0 4) u
    LinkedReplay (family base) a u (stageTrace u) v ∧ Engine base s v (staged (keyX s)) ∧
      v.rip = base + BitVec.ofNat 64 (argumentOffset 0) := by
  have site : u.rip = base + 120#64 := by rw [d.next,if_pos small]
  have r := d.engine.regs
  have address : u.regs.get .rsp + 0#64 = ((work s).slot .localX).base := by rw [r.stack]; rfl
  have fx := store_coordinate_effect u 0 4 r.live
  have grants : DataGrants a (storeCoordinate 0 4) u := by
    apply data_grants_of_events (store_events u false r.live)
    intro event member
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp member
    have bound : ∀ k ∈ ([0,8,16,24] : List Nat), k % 8 = 0 ∧ k + 8 ≤ 192 := by decide +kernel
    change Crypto.Poly1305.X86_64.DataPermitted a ⟨true,u.regs.get .rsp + 0#64 + BitVec.ofNat 64 i,8⟩
    rw [BitVec.add_zero]
    exact c.local_write r.stack i (bound i inside).2
  refine ⟨c.block path store_checked site grants fx.live,?_,?_⟩
  · have regs : Registers base s (execute (storeCoordinate 0 4) u) := by
      constructor <;> simp only [fx.registers,r.stack,r.input,r.output,r.pool,r.tag,fx.live]
    refine c.store_slot d.engine regs .localX _ _ small d.value ?_
    rw [fx.memory,← address]
    exact Crypto.P256.ModMul.X86_64.write_bytes _ _ _
  · rw [fx.pc,site,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.X86_64
