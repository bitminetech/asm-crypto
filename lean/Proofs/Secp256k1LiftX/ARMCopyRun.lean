import Proofs.Secp256k1LiftX.ARMCopy

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock writeLimbs)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def copyTrace (y : Bool) (u : State) := decodedEvents (copyCode y) u

def copySlot (y : Bool) : Slot := if y then .pointY else .pointZ

def copyInput (y : Bool) (base : BitVec 64) (s : State) :=
  if y then (work s).slot .localY else regionSlice (modulusTable base) 40 32

def copyNumber : Bool → Nat → Nat
  | true => yMont
  | false => fun _ => montgomery 1

attribute [local irreducible] yMont montgomery copyCode

theorem Invocation.copy_path {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace k}
    (path : LinkedExecution (imageAt base) s trace u) (e : Engine base s u k) (y : Bool)
    (known : y = true → k .localY = some (yMont (keyX s)))
    (site : u.pc = base + BitVec.ofNat 64 (copyOffset y)) :
    let v := runDecoded (copyCode y) u
    LinkedExecution (imageAt base) u (copyTrace y u) v ∧ Engine base s v (setSlot k (copySlot y) (copyNumber y (keyX s))) ∧
      v.pc = base + (if y then 372#64 else 440#64) := by
  have target : copyTarget y u = ((work s).slot (copySlot y)).base := by
    rw [copyTarget,e.regs.output]; cases y <;> rfl
  have source : copySource y u = (copyInput y base s).base := by
    rw [copySource,e.regs.stack,e.regs.pool]; cases y <;> rfl
  let words := Crypto.P256.ModAdd.ARM64.readLimbs u.mem (copyInput y base s).base
  have num : words.value = copyNumber y (keyX s) := by
    unfold words
    cases y <;> simp only [copyNumber,copyInput,if_true,Bool.false_eq_true,if_false]
    · exact (c.constants e).unit
    · exact (e.holds .localY (yMont (keyX s)) (known rfl)).1
  have bound : copyNumber y (keyX s) < prime := by
    cases y <;> simp only [copyNumber]
    · unfold montgomery; exact Nat.mod_lt _ (by decide +kernel)
    · exact (e.holds .localY (yMont (keyX s)) (known rfl)).2
  have read : ReadBlock u.mem (copySource y u) := by
    rw [source]
    cases y
    · have g := retains_readable path _ c.table
      exact readable_block _ _ 40 g.valid g.read (by change 40 + 32 ≤ 104; decide)
    · have g := retains_readable path _ (c.read_slot .localY)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
        readable_block _ _ 0 g.valid g.read (by change 0 + 32 ≤ 32; decide)
  have write : WriteBlock u.mem (copyTarget y u) := by
    rw [target]
    have g := retains_writable path _ (c.write_slot (copySlot y))
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      writable_block _ _ 0 g.valid g.write (by change 0 + 32 ≤ 32; decide)
  have done := copy_effect y u read write
  have live := done.live.trans e.regs.live
  refine ⟨c.block path (copy_checked y) site live,?_,?_⟩
  · refine c.store_slot e ⟨done.stack.trans e.regs.stack,done.input.trans e.regs.input,
      done.output.trans e.regs.output,done.pool.trans e.regs.pool,done.tag.trans e.regs.tag,live⟩
      _ words _ bound num ?_
    rw [done.memory,target,source]
  · rw [done.pc,site,BitVec.add_assoc]
    cases y <;> rfl

end Crypto.Secp256k1.LiftX.ARM64
