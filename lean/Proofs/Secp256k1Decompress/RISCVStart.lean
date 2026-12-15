import Proofs.Secp256k1Decompress.RISCVBlock
import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.Secp256k1.Decompress.RISCV64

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

open Crypto.Poly1305.RISCV64 (Op)
open Crypto.X25519.Add.RISCV64 (scalar)

def prologue := enter ++ setup
def dispatch (s : CPU) := execute prologue s

structure Setup (s t : CPU) : Prop where
  output : t.reg 18 = s.reg 11
  input : t.reg 10 = s.reg 10
  target : t.reg 11 = s.reg 2
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc + 8#64

set_option linter.unusedSimpArgs false in
theorem setup_effect (s : CPU) : Setup s (execute setup s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor <;> simp (config := {decide := true}) [setup, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    zero, BitVec.add_assoc]

theorem Invocation.dispatched {base : BitVec 64} {s : CPU} (c : Invocation base s) : Setup (opened s) (dispatch s) := by
  unfold dispatch prologue
  rw [execute_append]
  exact setup_effect (opened s)

theorem Invocation.prologue_events {base : Addr} {s : CPU} (c : Invocation base s) : dataEvents prologue s =
    (frameSlots.map fun slot => Access.write (s.reg 2 - 272#64 + BitVec.ofNat 64 (160 + 8 * slot.index)) .double) := by
  have pure : ∀ state, dataEvents setup state = [] := fun _ => rfl
  rw [prologue,dataEvents_append,pure,List.append_nil,enter_eq,caller_enter_data]
  simp only [Crypto.Poly1305.RISCV64.reservedStack,Crypto.Poly1305.RISCV64.savedOffset]
  rfl

theorem start_checked : checkedBlock 0 prologue = true := by decide +kernel

theorem Invocation.start_grants {base : Addr} {s : CPU} (c : Invocation base s) :
    DataGrants prologue s := by
  apply data_grants_of_events
  rw [c.prologue_events]
  intro event member
  obtain ⟨slot,inside,rfl⟩ := List.mem_map.mp member
  have bound : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  have small := bound slot inside
  have addr : s.reg 2 - 272#64 + BitVec.ofNat 64 (160 + 8 * slot.index) =
      (stackBuffer s).base + BitVec.ofNat 64 (544 + (160 + 8 * slot.index)) := by
    rw [← local_base, BitVec.ofNat_add 544,← BitVec.add_assoc]
    rfl
  rw [addr]
  exact c.stackWrite.window _ (by omega) (by change 544 + (160 + 8 * slot.index) + 8 ≤ 816; omega)

def startTrace (s : CPU) := blockTrace prologue s

theorem Invocation.start_path {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    Replay (imagesAt base) s (startTrace s) (dispatch s) := by
  have pc : s.pc = base + BitVec.ofNat 64 0 := by rw [c.pc]; simp
  exact c.block (.nil _) start_checked pc c.start_grants

end Crypto.Secp256k1.Decompress.RISCV64
