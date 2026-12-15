import Proofs.Secp256k1LiftX.X86Init

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs WriteBlock)
open Crypto.P256.PointLoad (read_written_limbs)
open Crypto.Poly1305.X86_64 (dataEvents data_grants_of_events storeImmediate store_immediate_effect localAccesses)

theorem Invocation.store_slot {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u v : Cpu} {k : SlotValues}
    (e : Engine base s u k) (regs : Registers base s v)
    (slot : Slot) (words : Words) (value : Nat) (bound : value < prime) (num : words.value = value)
    (memory : (byteView v.mem) = writeLimbs (byteView u.mem) ((work s).slot slot).base words) :
    Engine base s v (setSlot k slot value) := by
  have changed : (storage base s).Modifies (byteView v.mem) (byteView u.mem) slot := by
    rw [memory]
    exact Storage.write c.storage_valid slot words (fun _ _ => rfl)
  refine ⟨regs,e.frame.update c.storage_valid changed,changed.record c.storage_valid e.holds ?_ bound⟩
  change (Crypto.P256.ModAdd.ARM64.readLimbs (byteView v.mem) ((work s).slot slot).base).value = value
  rw [memory,read_written_limbs,num]

def initOffsets (one : Bool) : List Nat := if one then [128,136,144,152] else [160,168,176,184]

theorem init_data (one : Bool) (s : Cpu) (live : s.ms = none) :
    dataEvents (initCode one) s = some ((initOffsets one).map fun off =>
      ⟨true,s.regs.get .rsp + BitVec.ofNat 64 off,8⟩) := by
  have clean (t : Cpu) (off val : Val) :
      localAccesses t (storeImmediate .rsp off val 12) = some [⟨true,t.regs.get .rsp + off,8⟩] := by
    simp [storeImmediate,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,BitVec.add_comm]
  cases one <;> simp [initCode,initOffsets,dataEvents,clean,store_immediate_effect,live]

private theorem fits (one : Bool) (i : Nat) (inside : i ∈ initOffsets one) :
    i % 8 = 0 ∧ i + 8 ≤ 192 := by
  cases one <;> simp [initOffsets] at inside <;> omega

def initTrace (one : Bool) (u : Cpu) := parentTrace (initCode one) u

theorem Invocation.init_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace k}
    (path : LinkedReplay (family base) a s trace u) (e : Engine base s u k) (one : Bool)
    (site : u.rip = base + BitVec.ofNat 64 (initOffset one)) :
    let v := execute (initCode one) u
    LinkedReplay (family base) a u (initTrace one u) v ∧
      Engine base s v (setSlot k (initSlot one) (if one then 1 else 0)) ∧
      v.rip = base + BitVec.ofNat 64 (argumentOffset (if one then 6 else 7)) := by
  have address : u.regs.get .rsp + initAddress one = ((work s).slot (initSlot one)).base := by
    rw [e.regs.stack]; cases one <;> rfl
  have init := initialize_slot one u e.regs.live
  have grants : Crypto.Poly1305.X86_64.DataGrants a (initCode one) u := by
    apply data_grants_of_events (init_data one u e.regs.live)
    intro event member
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp member
    exact c.local_write e.regs.stack i (fits one i inside).2
  refine ⟨c.block path (init_checked one) site grants init.live,?_,?_⟩
  · refine c.store_slot e ⟨init.stack.trans e.regs.stack,init.input.trans e.regs.input,
      init.output.trans e.regs.output,init.pool.trans e.regs.pool,init.tag.trans e.regs.tag,init.live⟩
      _ (initWords one) _ (by cases one <;> decide +kernel) (by cases one <;> rfl) ?_
    rw [init.memory,address]
  · rw [init.pc,site,BitVec.add_assoc]
    cases one <;> rfl

end Crypto.Secp256k1.LiftX.X86_64
