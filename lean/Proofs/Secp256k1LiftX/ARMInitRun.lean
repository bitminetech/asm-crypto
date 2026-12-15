import Proofs.Secp256k1LiftX.ARMInit

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs WriteBlock)
open Crypto.P256.PointLoad (read_written_limbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Secp256k1.ModPow.ARM64 (writable_block)

theorem Invocation.store_slot {base : BitVec 64} {s : State} (c : Invocation base s) {u v : State} {k : SlotValues}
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

def initTrace (one : Bool) (u : State) := decodedEvents (initCode one) u

theorem Invocation.init_path {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace k}
    (path : LinkedExecution (imageAt base) s trace u) (e : Engine base s u k) (one : Bool)
    (site : u.pc = base + BitVec.ofNat 64 (initOffset one)) :
    let v := runDecoded (initCode one) u
    LinkedExecution (imageAt base) u (initTrace one u) v ∧
      Engine base s v (setSlot k (initSlot one) (if one then 1 else 0)) ∧
      v.pc = base + BitVec.ofNat 64 (argumentOffset (if one then 6 else 7)) := by
  have address : u.sp + initAddress one = ((work s).slot (initSlot one)).base := by
    rw [e.regs.stack]; cases one <;> rfl
  have g := retains_writable path _ (c.write_slot (initSlot one))
  have writes : WriteBlock u.mem (u.sp + initAddress one) := by
    rw [address]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      writable_block _ _ 0 g.valid g.write (by change 0 + 32 ≤ 32; decide)
  have init := initialize_slot one u writes
  have live := init.live.trans e.regs.live
  refine ⟨c.block path (init_checked one) site live,?_,?_⟩
  · refine c.store_slot e ⟨init.stack.trans e.regs.stack,init.input.trans e.regs.input,
      init.output.trans e.regs.output,init.pool.trans e.regs.pool,init.tag.trans e.regs.tag,live⟩
      _ (initWords one) _ (by cases one <;> decide +kernel) (by cases one <;> rfl) ?_
    rw [init.memory,address]
  · rw [init.pc,site,BitVec.add_assoc]
    cases one <;> rfl

end Crypto.Secp256k1.LiftX.ARM64
