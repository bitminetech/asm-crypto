import Proofs.Secp256k1LiftX.RISCVRange
import Proofs.P256PointLoad.RISCVCoordinateGrants

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 700000

open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (data_grants_of_events dataEvents DataGrants)

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (dataEvents_append)
open Crypto.P256.PointLoad.RISCV64 (comparison_observations coordinate_observations
  coordinateReads modulusReads readCoordinates compareModulus errorStatus reject)

theorem range_events (s : CPU) :
    dataEvents checkX s = coordinateReads (s.reg 18) 1 ++ modulusReads (s.reg 27) := by
  let decoded := execute (readCoordinates 1) s
  have pool : decoded.reg 27 = s.reg 27 :=
    Crypto.Poly1305.RISCV64.execute_keeps_register (readCoordinates 1) s 27 (by decide +kernel)
  have pure : ∀ k, dataEvents [errorStatus, reject 260#64] k = [] := fun _ => rfl
  rw [checkX,dataEvents_append,coordinate_observations,dataEvents_append,
    comparison_observations decoded,pool,pure,List.append_nil]

theorem range_checked : checkedBlock 56 checkX = true := by decide +kernel

theorem Invocation.parse_grants {base : Addr} {s : CPU} (c : Invocation base s) :
    DataGrants checkX (dispatch s) := by
  apply data_grants_of_events
  rw [range_events,c.dispatched.regs.input,c.dispatched.regs.pool]
  intro event member
  rcases List.mem_append.mp member with input | table
  · have access := retain_read c.start_path c.input
    have byte (k : Nat) (h : k < 33) :
        (Access.read ((inputBuffer s).base + BitVec.ofNat 64 k) .byte).permitted (dispatch s).mem = true := by
      simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,beq_self_eq_true,Bool.true_and]
      exact access.bytes _ (Crypto.ARM64.Imported.caller_region_contains_offset _ access.extent k h)
    obtain ⟨start,chunk,found⟩ := List.mem_flatMap.mp input
    have bound : start + 8 ≤ 33 := by simp at chunk; omega
    rcases List.mem_cons.mp found with rfl | rest
    · exact byte start (by omega)
    · obtain ⟨j,jt,rfl⟩ := List.mem_map.mp rest
      have small := List.mem_range.mp jt
      rw [← BitVec.ofNat_add]
      exact byte _ (by omega)
  · obtain ⟨off,inside,rfl⟩ := List.mem_map.mp table
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · exact (retain_read c.start_path c.table).window 0 (by decide) (by decide : 0 + 8 ≤ 104)
    · exact (retain_read c.start_path c.table).window 8 (by decide) (by decide : 8 + 8 ≤ 104)
    · exact (retain_read c.start_path c.table).window 16 (by decide) (by decide : 16 + 8 ≤ 104)
    · exact (retain_read c.start_path c.table).window 24 (by decide) (by decide : 24 + 8 ≤ 104)

def rangeTrace (s : CPU) := blockTrace checkX (dispatch s)

theorem Invocation.parse_path {base : BitVec 64} {s : CPU} (c : Invocation base s)
    (site : (dispatch s).pc = base + 56#64) :
    Replay (imagesAt base) (dispatch s) (rangeTrace s) (parsed s) :=
  c.block c.start_path range_checked site c.parse_grants

end Crypto.Secp256k1.LiftX.RISCV64
