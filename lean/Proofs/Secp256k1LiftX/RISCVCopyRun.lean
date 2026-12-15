import Proofs.Secp256k1LiftX.RISCVCopy
import Proofs.P256PointLoad.RISCVCopyOne

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock writeLimbs)
open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Op execute dataEvents dataEvents_append data_grants_of_events)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.PointLoad (copyLimbs copy_limbs_effect)

namespace Candidate

private theorem word_events (source target : Nat) (s : CPU) :
    dataEvents (copyPiece source target) s =
      [Access.read (s.reg 2 + BitVec.ofNat 64 source) .double,
       Access.write (s.reg 9 + BitVec.ofNat 64 target) .double] := by
  simp (config := {decide := true}) [copyPiece, dataEvents, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.reg_put]

private theorem word_reg (source target : Nat) (s : CPU) (r : Crypto.RISCV64.Reg) (other : r ≠ 5#5) :
    (execute (copyPiece source target) s).reg r = s.reg r := by
  rw [copy_piece_effect]
  change (s.put 5 _).reg r = s.reg r
  by_cases zero : r = 0#5
  · subst r
    rw [Crypto.RISCV64.reg_put]
    exact (Crypto.RISCV64.reg_zero s).symm
  · simp [Crypto.RISCV64.reg_put, zero, other]

theorem copy_events (s : CPU) :
    dataEvents copyOne s = copyOffsets.flatMap (fun pos =>
      [Access.read (s.reg 2 + BitVec.ofNat 64 pos.1) .double,
       Access.write (s.reg 9 + BitVec.ofNat 64 pos.2) .double]) := by
  simp (config := {decide := true}) only [copyOne, copyOffsets, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, dataEvents_append, execute_append, word_events, word_reg,
    show 9#5 ≠ 5#5 by decide, show 2#5 ≠ 5#5 by decide]

end Candidate

theorem Invocation.copy_grants {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace} (path : Replay (imagesAt base) s trace u)
    (regs : Registers base s u) (y : Bool) :
    Crypto.Poly1305.RISCV64.DataGrants (copyCode y) u := by
  have pool := retain_read path c.table
  have output := retain_write path c.output
  cases y with
  | false =>
    apply data_grants_of_events
    rw [show copyCode _ = Crypto.P256.PointLoad.RISCV64.copyOne from rfl,Crypto.P256.PointLoad.RISCV64.copy_events]
    intro event member
    simp only [Crypto.P256.PointLoad.copyOffsets,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at member
    rw [regs.output,regs.pool] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pool.window 40 (by decide) (by change 40 + 8 ≤ 104; decide)
    · exact output.window 64 (by decide) (by change 64 + 8 ≤ 96; decide)
    · exact pool.window 48 (by decide) (by change 48 + 8 ≤ 104; decide)
    · exact output.window 72 (by decide) (by change 72 + 8 ≤ 96; decide)
    · exact pool.window 56 (by decide) (by change 56 + 8 ≤ 104; decide)
    · exact output.window 80 (by decide) (by change 80 + 8 ≤ 96; decide)
    · exact pool.window 64 (by decide) (by change 64 + 8 ≤ 104; decide)
    · exact output.window 88 (by decide) (by change 88 + 8 ≤ 96; decide)
  | true =>
    apply data_grants_of_events
    rw [show copyCode _ = Candidate.copyOne from rfl,Candidate.copy_events]
    intro event member
    simp only [Candidate.copyOffsets,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at member
    rw [regs.output] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c.local_read path regs.stack 64 (by decide) (by decide)
    · exact output.window 32 (by decide) (by change 32 + 8 ≤ 96; decide)
    · exact c.local_read path regs.stack 72 (by decide) (by decide)
    · exact output.window 40 (by decide) (by change 40 + 8 ≤ 96; decide)
    · exact c.local_read path regs.stack 80 (by decide) (by decide)
    · exact output.window 48 (by decide) (by change 48 + 8 ≤ 96; decide)
    · exact c.local_read path regs.stack 88 (by decide) (by decide)
    · exact output.window 56 (by decide) (by change 56 + 8 ≤ 96; decide)

def copyTrace (y : Bool) (u : CPU) := blockTrace (copyCode y) u

def copySlot (y : Bool) : Slot := if y then .pointY else .pointZ

def copyInput (y : Bool) (base : BitVec 64) (s : CPU) :=
  if y then (work s).slot .localY else regionSlice (modulusTable base) 40 32

def copyNumber : Bool → Nat → Nat
  | true => yMont
  | false => fun _ => montgomery 1

attribute [local irreducible] yMont montgomery copyCode

theorem Invocation.copy_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace k}
    (path : Replay (imagesAt base) s trace u) (e : Engine base s u k) (y : Bool)
    (known : y = true → k .localY = some (yMont (keyX s)))
    (site : u.pc = base + BitVec.ofNat 64 (copyOffset y)) :
    let v := execute (copyCode y) u
    Replay (imagesAt base) u (copyTrace y u) v ∧ Engine base s v (setSlot k (copySlot y) (copyNumber y (keyX s))) ∧
      v.pc = base + (if y then 612#64 else 680#64) := by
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
  have done := copy_effect y u
  have valid : (copyInput y base s).Valid := by
    cases y
    · exact regionSlice_valid (modulusTable base) 40 32 c.table.extent (by change 40 + 32 ≤ 104; decide)
    · exact c.work_valid.slot _
  have separate : ((work s).slot (copySlot y)).Disjoint (copyInput y base s) := by
    cases y
    · exact disjoint_subsets (c.storage_valid.slotDisjoint .pointZ _ c.stackTable c.outputTable)
        (fun _ h => h) (regionSlice_inside (modulusTable base) 40 32 c.table.extent (by change 40 + 32 ≤ 104; decide))
    · exact c.work_valid.disjoint (show Slot.pointY ≠ .localY by decide)
  have contents := copy_limbs_effect u.mem (copyInput y base s) ((work s).slot (copySlot y))
    valid (c.work_valid.slot _) (by cases y <;> rfl) rfl separate
  refine ⟨c.block path (copy_checked y) site (c.copy_grants path e.regs y),?_,?_⟩
  · refine c.store_slot e ⟨done.stack.trans e.regs.stack,done.input.trans e.regs.input,
      done.output.trans e.regs.output,done.pool.trans e.regs.pool,done.tag.trans e.regs.tag⟩
      _ words _ bound num ?_
    rw [done.memory,target,source,contents]
  · rw [done.pc,site,BitVec.add_assoc]
    cases y <;> rfl

end Crypto.Secp256k1.LiftX.RISCV64
