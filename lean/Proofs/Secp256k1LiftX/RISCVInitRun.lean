import Proofs.Secp256k1LiftX.RISCVInit

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs WriteBlock)
open Crypto.P256.PointLoad (read_written_limbs)
open Crypto.RISCV64 (Access reg_put)
open Crypto.Poly1305.RISCV64 (Op scalar dataEvents data_grants_of_events)

theorem Invocation.store_slot {base : BitVec 64} {s : CPU} (c : Invocation base s) {u v : CPU} {k : SlotValues}
    (e : Engine base s u k) (regs : Registers base s v)
    (slot : Slot) (words : Words) (value : Nat) (bound : value < prime) (num : words.value = value)
    (memory : v.mem = writeLimbs u.mem ((work s).slot slot).base words) :
    Engine base s v (setSlot k slot value) := by
  have changed : (storage base s).Modifies v.mem u.mem slot := by
    rw [memory]
    exact Storage.write c.storage_valid slot words (fun _ _ => rfl)
  refine ⟨regs,e.frame.update c.storage_valid changed,changed.record c.storage_valid e.holds ?_ bound⟩
  change (Crypto.P256.ModAdd.ARM64.readLimbs v.mem ((work s).slot slot).base).value = value
  rw [memory,read_written_limbs,num]

def initOffsets (one : Bool) : List Nat := if one then [128,136,144,152] else [160,168,176,184]

theorem init_data (one : Bool) (s : CPU) :
    dataEvents (initCode one) s =
      (initOffsets one).map fun off => Access.write (s.reg 2 + BitVec.ofNat 64 off) .double := by
  cases one <;> simp (config := {decide := true}) [initCode,initOffsets,dataEvents,Op.accesses,Op.step,scalar,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Instruction.step,reg_put]

private theorem fits (one : Bool) (i : Nat) (inside : i ∈ initOffsets one) :
    i % 8 = 0 ∧ i + 8 ≤ 192 := by
  cases one <;> simp [initOffsets] at inside <;> omega

def initTrace (one : Bool) (u : CPU) := blockTrace (initCode one) u

theorem Invocation.init_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace k}
    (path : Replay (imagesAt base) s trace u) (e : Engine base s u k) (one : Bool)
    (site : u.pc = base + BitVec.ofNat 64 (initOffset one)) :
    let v := execute (initCode one) u
    Replay (imagesAt base) u (initTrace one u) v ∧
      Engine base s v (setSlot k (initSlot one) (if one then 1 else 0)) ∧
      v.pc = base + BitVec.ofNat 64 (argumentOffset (if one then 6 else 7)) := by
  have address : u.reg 2 + initAddress one = ((work s).slot (initSlot one)).base := by
    rw [e.regs.stack]; cases one <;> rfl
  have init := initialize_slot one u
  have grants : Crypto.Poly1305.RISCV64.DataGrants (initCode one) u := by
    apply data_grants_of_events
    rw [init_data]
    intro event member
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp member
    exact c.local_write path e.regs.stack i (fits one i inside).1 (fits one i inside).2
  refine ⟨c.block path (init_checked one) site grants,?_,?_⟩
  · refine c.store_slot e ⟨init.stack.trans e.regs.stack,init.input.trans e.regs.input,
      init.output.trans e.regs.output,init.pool.trans e.regs.pool,init.tag.trans e.regs.tag⟩
      _ (initWords one) _ (by cases one <;> decide +kernel) (by cases one <;> rfl) ?_
    rw [init.memory,address]
  · rw [init.pc,site,BitVec.add_assoc]
    cases one <;> rfl

end Crypto.Secp256k1.LiftX.RISCV64
