import Proofs.SHA512Blocks.RISCV64OrdinaryFinalMark

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute caller_enter_execution caller_return_memory callerLeave savedBase)
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (runTailCopy_result tailCopySetup_effect)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

private theorem copySetupMemory (s : CPU) : (tailStart s).mem = s.mem := rfl

private theorem copiedSourceAddress (p : Addr) (offset first j : Nat) :
    (p + BitVec.ofNat 64 (offset + first)) + BitVec.ofNat 64 j =
      p + BitVec.ofNat 64 (offset + (first + j)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem ordinaryTailSource {base : Addr} (c : Invocation base) (j : Nat) (hit : j < tailLength c) :
    let start := tailStart (afterBlocks (updateEntry c.view))
    start.mem.read8 (start.reg 9#5 + BitVec.ofNat 64 j) =
      c.message.bytes[128 * (c.message.bytes.size / 128) + j]!.toBitVec := by
  let before := afterBlocks (updateEntry c.view)
  let start := tailStart before
  let first := 128 * (c.message.bytes.size / 128)
  let addr := c.view.reg 10#5 + BitVec.ofNat 64 (c.message.offset + (first + j))
  have within : first + j < c.message.bytes.size := by
    have complete := Nat.mod_add_div c.message.bytes.size 128
    change j < c.message.bytes.size % 128 at hit
    omega
  have atSource := (tailCopySetup_effect before).source.trans (ordinaryTailEntry c).source
  have location : start.reg 9#5 + BitVec.ofNat 64 j = addr :=
    (congrArg (· + BitVec.ofNat 64 j) atSource).trans (copiedSourceAddress _ _ _ _)
  have loc : addr = (c.memory.payload c.message).base + BitVec.ofNat 64 (first + j) := by
    change c.view.reg 10#5 + BitVec.ofNat 64 (c.message.offset + (first + j)) =
      (c.view.reg 10#5 + BitVec.ofNat 64 c.message.offset) + BitVec.ofNat 64 (first + j)
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have inside : (c.memory.payload c.message).Contains addr :=
    Eq.mp (congrArg (c.memory.payload c.message).Contains loc.symm)
      (caller_region_contains_offset _ c.caller.memory.payload_valid _ within)
  have input := c.caller.memory.payload_inside inside
  have denied : ((c.view.mem.perm addr).w && !(c.view.mem.perm addr).x) = false := by
    cases writable : ((c.view.mem.perm addr).w && !(c.view.mem.perm addr).x)
    · rfl
    · rcases c.scoped.write addr writable with digest | frame
      · exact (c.caller.memory.digestInput addr ⟨digest, input⟩).elim
      · exact (c.caller.memory.frameInput addr ⟨frame, input⟩).elim
  obtain ⟨_, path⟩ := ordinaryAfterBlocks_borrowed c
  have known := c.encoded.bytes ⟨first + j, within⟩
  have value : c.view.mem.read8 addr = c.message.bytes[first + j]!.toBitVec :=
    known.trans (by rw [getElem!_pos c.message.bytes _ within])
  exact (congrArg (fun p : Addr => start.mem.read8 p) location).trans
    ((congrArg (fun mem : Arm64.Memory => mem.read8 addr) (copySetupMemory before)).trans
      ((read8_of_cell addr (path.keepsUnwritable addr denied)).trans value))

private theorem copyThenClose_mem (before : CPU) (n : Nat)
    (finish : (runSeedCopy (tailStart before) n).reg 6#5 = 0#64) :
    (tailReturned before n).mem = (runSeedCopy (tailStart before) n).mem := by
  let copied := runSeedCopy (tailStart before) n
  have stop : (tailEnd before n).mem = copied.mem :=
    (congrArg CPU.mem (seedCopyGuard_out copied finish)).trans (Crypto.RISCV64.memory_advance copied 20)
  exact (caller_return_memory 0 (tailStatus before n)).trans
    ((seedFinalizeStatus_effect (tailEnd before n)).2.2.1.trans stop)

private theorem finalArgsMemory (s : CPU) : (execute wrapperFinalArgs s).mem = s.mem := rfl

private theorem separatedTailFromSave (sp : Addr) (j : Fin 128) :
    104 ≤ (sp - 320#64 + 72#64 + BitVec.ofNat 64 j.val - (sp - 432#64)).toNat := by
  have delta (x a b : Addr) : x + a - (x + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      x + a = a + x := by ac_rfl
      _ = (a - b + b) + x := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (x + b) := by ac_rfl
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc, delta]
  revert j
  decide +kernel

private theorem tailByteAfterFrame (before after original : Arm64.Memory) (a p : Addr) (saved : Nat → Addr)
    (snapshot : after = Crypto.HMACSHA256.ARM64.writeWords before a saved 13)
    (outside : 104 ≤ (p - a).toNat) (equal : before = original) :
    after.read8 p = original.read8 p :=
  (read8_of_cell p ((congrArg (fun m : Arm64.Memory => m.cells p) snapshot).trans
    (writeWords_outside before a saved 13 p outside))).trans (congrArg (fun m : Arm64.Memory => m.read8 p) equal)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem ordinaryMarkedTail {base : Addr} (c : Invocation base) (j : Nat) (hit : j < tailLength c) :
    (markEntry c).mem.read8 (seedBuffer (markEntry c) + BitVec.ofNat 64 j) =
      c.message.bytes[128 * (c.message.bytes.size / 128) + j]!.toBitVec := by
  let before := afterBlocks (updateEntry c.view)
  let start := tailStart before
  let n := tailLength c
  let copy := runSeedCopy start n
  let final := arbitraryFinalEntry c.view c.message.bytes.size
  let addr := c.view.reg 2#5 - 320#64 + 72#64 + BitVec.ofNat 64 j
  have prep := (ordinaryTailSetup c).memory
  have model := runTailCopy_result start n prep.fit prep.count prep.separate n (Nat.le_refl _)
  have count : copy.reg 6#5 = 0#64 := model.count.trans (by rw [Nat.sub_self])
  have pointer := congrArg (· + BitVec.ofNat 64 j)
    ((tailCopySetup_effect before).destination.trans (congrArg (· + 72#64) (ordinaryTailEntry c).context))
  have copied : copy.mem.read8 addr = c.message.bytes[128 * (c.message.bytes.size / 128) + j]!.toBitVec :=
    (congrArg copy.mem.read8 pointer).symm.trans ((model.copied j hit).trans (ordinaryTailSource c j hit))
  have finalMem : final.mem = (tailReturned before n).mem := finalArgsMemory (tailReturned before n)
  have activeMem : final.mem = copy.mem := finalMem.trans (copyThenClose_mem before n count)
  have saved : savedBase final = c.view.reg 2#5 - 432#64 := by
    rw [savedBase, show final.reg 2#5 = _ from (ordinaryFinalEntry c).stack, BitVec.sub_sub]
    rfl
  have safe : 104 ≤ (addr - savedBase final).toNat := by
    rw [saved]
    exact separatedTailFromSave (c.view.reg 2#5) ⟨j, hit.trans (Nat.mod_lt _ (by decide))⟩
  have effects := (caller_enter_execution final 0).2.2
  have buffer : seedBuffer (markEntry c) = c.view.reg 2#5 - 320#64 + 72#64 :=
    congrArg (· + 72#64) (markEntryGeometry c).2.1
  generalize startMem : (markEntry c).mem = opened
  have effect : opened = Crypto.HMACSHA256.ARM64.writeWords final.mem (savedBase final)
      (fun k => final.reg (frameSlot k).register) 13 := startMem.symm.trans effects
  have byte := tailByteAfterFrame final.mem opened copy.mem (savedBase final) addr _ effect safe activeMem
  exact (congrArg opened.read8 (congrArg (· + BitVec.ofNat 64 j) buffer)).trans (byte.trans copied)

end Crypto.SHA512Blocks.RISCV64.Caller
