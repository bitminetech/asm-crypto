import Proofs.Secp256k1LiftX.RISCVDispatch
import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_data dataEvents dataEvents_append data_grants_of_events DataGrants)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

theorem Invocation.prologue_events {base : Addr} {s : CPU} (c : Invocation base s) : dataEvents prologue s =
    (frameSlots.map fun slot => Access.write (s.reg 2 - 304#64 + BitVec.ofNat 64 (192 + 8 * slot.index)) .double) ++
      [Access.read (s.reg 10) .byte] := by
  have pure : ∀ state, dataEvents setup state = [] := fun _ => rfl
  have tag (state : CPU) : dataEvents testTag state = [Access.read (state.reg 18) .byte] := by
    change [Access.read (state.reg 18 + 0#64) .byte] = _
    rw [BitVec.add_zero]
  have input : (execute setup (execute enter s)).reg 18 = s.reg 10 := c.config.input.trans c.saved.input
  rw [prologue,dataEvents_append,dataEvents_append,pure,List.append_nil,execute_append,tag,input,enter_eq,caller_enter_data]
  simp only [Crypto.Poly1305.RISCV64.reservedStack,Crypto.Poly1305.RISCV64.savedOffset]
  rfl

theorem start_checked : checkedBlock 0 prologue = true := by decide +kernel

theorem Invocation.start_grants {base : Addr} {s : CPU} (c : Invocation base s) :
    DataGrants prologue s := by
  apply data_grants_of_events
  rw [c.prologue_events]
  intro event member
  rcases List.mem_append.mp member with left | right
  · obtain ⟨slot,inside,rfl⟩ := List.mem_map.mp left
    have bound : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
    have small := bound slot inside
    have addr : s.reg 2 - 304#64 + BitVec.ofNat 64 (192 + 8 * slot.index) =
        (stackBuffer s).base + BitVec.ofNat 64 (240 + (192 + 8 * slot.index)) := by
      rw [← local_base, BitVec.ofNat_add 240,← BitVec.add_assoc]
      rfl
    rw [addr]
    exact c.stackWrite.window _ (by omega) (by change 240 + (192 + 8 * slot.index) + 8 ≤ 544; omega)
  · obtain rfl := List.mem_singleton.mp right
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,beq_self_eq_true,Bool.true_and]
    exact c.input.bytes _ (input_base_hit s)

def startTrace (s : CPU) := blockTrace prologue s

theorem Invocation.start_path {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    Replay (imagesAt base) s (startTrace s) (dispatch s) := by
  have pc : s.pc = base + BitVec.ofNat 64 0 := by rw [c.pc]; simp
  exact c.block (.nil _) start_checked pc c.start_grants

end Crypto.Secp256k1.LiftX.RISCV64
