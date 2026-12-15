import Proofs.Secp256k1LiftX.X86Range

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 700000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (data_grants_of_events dataEvents DataGrants)

open Crypto.P256.PointLoad.X86_64 (coordinate_observations modulusReads inputReads)
open Crypto.Secp256k1.ModPow.X86_64 (checked_access)

theorem Invocation.parse_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    DataGrants a checkX (dispatch s) := by
  apply data_grants_of_events (coordinate_observations (dispatch s) 1 443#64 c.dispatched.regs.live)
  rw [c.dispatched.regs.input,c.dispatched.regs.pool]
  intro event member
  rcases List.mem_append.mp member with input | table
  · obtain ⟨off,inside,rfl⟩ := List.mem_map.mp input
    have fits : off + 8 ≤ 33 := by simp at inside; omega
    exact checked_access false c.input.extent c.input.read off 8 fits
  · obtain ⟨off,inside,rfl⟩ := List.mem_map.mp table
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · exact checked_access false c.table.extent c.table.read 0 8 (by decide : 0 + 8 ≤ 104)
    · exact checked_access false c.table.extent c.table.read 8 8 (by decide : 8 + 8 ≤ 104)
    · exact checked_access false c.table.extent c.table.read 16 8 (by decide : 16 + 8 ≤ 104)
    · exact checked_access false c.table.extent c.table.read 24 8 (by decide : 24 + 8 ≤ 104)

def rangeTrace (s : Cpu) := parentTrace checkX (dispatch s)

theorem Invocation.parse_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s)
    (site : (dispatch s).rip = base + 54#64) :
    LinkedReplay (family base) a (dispatch s) (rangeTrace s) (parsed s) :=
  c.block c.start_path coordinate_checked site c.parse_grants (c.parse site).engine.regs.live

end Crypto.Secp256k1.LiftX.X86_64
