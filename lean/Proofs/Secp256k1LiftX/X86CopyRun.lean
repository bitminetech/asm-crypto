import Proofs.Secp256k1LiftX.X86Copy
import Proofs.P256PointLoad.X86CopyOne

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
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock writeLimbs)
open X86
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (DataAccess caller_outside_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (localAccesses dataEvents dataEvents_append data_grants_of_events)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.PointLoad (copyLimbs copy_limbs_effect)
open Crypto.Secp256k1.ModPow.X86_64 (checked_access)

namespace Candidate

private theorem word_events (source target : Nat) (s : Cpu) (live : s.ms = none) :
    dataEvents (copyPiece source target) s =
      some [⟨false, s.regs.get .rsp + BitVec.ofNat 64 source, 8⟩,
            ⟨true, s.regs.get .rbx + BitVec.ofNat 64 target, 8⟩] := by
  let read : Instr := ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp (BitVec.ofNat 64 source))), 5⟩
  let write : Instr := ⟨.mov .q (.mem (fromReg .rbx (BitVec.ofNat 64 target))) (.reg .rax), 4⟩
  have accessed : localAccesses s read = some [⟨false, s.regs.get .rsp + BitVec.ofNat 64 source, 8⟩] := by
    simp [read, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]
  have changed : localAccesses (step read s) write = some [⟨true, s.regs.get .rbx + BitVec.ofNat 64 target, 8⟩] := by
    show localAccesses (step ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp (BitVec.ofNat 64 source))), 5⟩ s) write = _
    rw [step_mov_reg_mem _ _ _ live rfl]
    simp [write, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  change dataEvents [read, write] s = _
  simp only [dataEvents, accessed, changed, Option.bind_some, Option.map_some, List.append_nil]
  rfl

private theorem word_reg (source target : Nat) (s : Cpu) (live : s.ms = none) (r : GPR) (other : r ≠ .rax) :
    (execute (copyPiece source target) s).regs.get r = s.regs.get r := by
  rw [copy_piece_effect _ _ _ live]
  exact Regs.get_set_ne _ _ _ _ (Ne.symm other)

private theorem word_live (source target : Nat) (s : Cpu) (live : s.ms = none) :
    (execute (copyPiece source target) s).ms = none := by rw [copy_piece_effect _ _ _ live]; exact live

theorem copy_events (s : Cpu) (live : s.ms = none) :
    dataEvents copyOne s = some (copyOffsets.flatMap (fun pos =>
      [⟨false, s.regs.get .rsp + BitVec.ofNat 64 pos.1, 8⟩,
       ⟨true, s.regs.get .rbx + BitVec.ofNat 64 pos.2, 8⟩])) := by
  simp only [copyOne, copyOffsets, List.flatMap_cons, List.flatMap_nil, List.append_nil, dataEvents_append]
  have first := word_live 64 32 s live
  have second := word_live 72 40 _ first
  have third := word_live 80 48 _ second
  simp only [word_events _ _ _ live, word_events _ _ _ first, word_events _ _ _ second, word_events _ _ _ third,
    Option.bind_some, Option.map_some, List.append_assoc]
  have one (r : GPR) (h : r ≠ .rax) := word_reg 64 32 s live r h
  have two (r : GPR) (h : r ≠ .rax) := (word_reg 72 40 _ first r h).trans (one r h)
  have three (r : GPR) (h : r ≠ .rax) := (word_reg 80 48 _ second r h).trans (two r h)
  rw [one .rsp (by decide), one .rbx (by decide), two .rsp (by decide), two .rbx (by decide),
    three .rsp (by decide), three .rbx (by decide)]

end Candidate

theorem Invocation.copy_grants {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace} (path : LinkedReplay (family base) a s trace u)
    (regs : Registers base s u) (y : Bool) :
    Crypto.Poly1305.X86_64.DataGrants a (copyCode y) u := by
  cases y with
  | false =>
    apply data_grants_of_events (Crypto.P256.PointLoad.X86_64.copy_events u regs.live)
    intro event member
    simp only [Crypto.P256.PointLoad.copyOffsets,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at member
    rw [regs.output,regs.pool] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked_access false c.table.extent c.table.read 40 8 (by change 40 + 8 ≤ 104; decide)
    · exact checked_access true c.output.extent c.output.write 64 8 (by change 64 + 8 ≤ 96; decide)
    · exact checked_access false c.table.extent c.table.read 48 8 (by change 48 + 8 ≤ 104; decide)
    · exact checked_access true c.output.extent c.output.write 72 8 (by change 72 + 8 ≤ 96; decide)
    · exact checked_access false c.table.extent c.table.read 56 8 (by change 56 + 8 ≤ 104; decide)
    · exact checked_access true c.output.extent c.output.write 80 8 (by change 80 + 8 ≤ 96; decide)
    · exact checked_access false c.table.extent c.table.read 64 8 (by change 64 + 8 ≤ 104; decide)
    · exact checked_access true c.output.extent c.output.write 88 8 (by change 88 + 8 ≤ 96; decide)
  | true =>
    apply data_grants_of_events (Candidate.copy_events u regs.live)
    intro event member
    simp only [Candidate.copyOffsets,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at member
    rw [regs.output] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c.local_read regs.stack 64 (by decide)
    · exact checked_access true c.output.extent c.output.write 32 8 (by change 32 + 8 ≤ 96; decide)
    · exact c.local_read regs.stack 72 (by decide)
    · exact checked_access true c.output.extent c.output.write 40 8 (by change 40 + 8 ≤ 96; decide)
    · exact c.local_read regs.stack 80 (by decide)
    · exact checked_access true c.output.extent c.output.write 48 8 (by change 48 + 8 ≤ 96; decide)
    · exact c.local_read regs.stack 88 (by decide)
    · exact checked_access true c.output.extent c.output.write 56 8 (by change 56 + 8 ≤ 96; decide)

def copyTrace (y : Bool) (u : Cpu) := parentTrace (copyCode y) u

def copySlot (y : Bool) : Slot := if y then .pointY else .pointZ

def copyInput (y : Bool) (base : BitVec 64) (s : Cpu) :=
  if y then (work s).slot .localY else regionSlice (modulusTable base) 40 32

def copyNumber : Bool → Nat → Nat
  | true => yMont
  | false => fun _ => montgomery 1

attribute [local irreducible] yMont montgomery copyCode

theorem Invocation.copy_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace k}
    (path : LinkedReplay (family base) a s trace u) (e : Engine base s u k) (y : Bool)
    (known : y = true → k .localY = some (yMont (keyX s)))
    (site : u.rip = base + BitVec.ofNat 64 (copyOffset y)) :
    let v := execute (copyCode y) u
    LinkedReplay (family base) a u (copyTrace y u) v ∧ Engine base s v (setSlot k (copySlot y) (copyNumber y (keyX s))) ∧
      v.rip = base + (if y then 441#64 else 558#64) := by
  have target : copyTarget y u = ((work s).slot (copySlot y)).base := by
    rw [copyTarget,e.regs.output]; cases y <;> rfl
  have source : copySource y u = (copyInput y base s).base := by
    rw [copySource,e.regs.stack,e.regs.pool]; cases y <;> rfl
  let words := Crypto.P256.ModAdd.ARM64.readLimbs (byteView u.mem) (copyInput y base s).base
  have num : words.value = copyNumber y (keyX s) := by
    unfold words
    cases y <;> simp only [copyNumber,copyInput,if_true,Bool.false_eq_true,if_false]
    · exact (c.constants e).unit
    · exact (e.holds .localY (yMont (keyX s)) (known rfl)).1
  have bound : copyNumber y (keyX s) < prime := by
    cases y <;> simp only [copyNumber]
    · unfold montgomery; exact Nat.mod_lt _ (by decide +kernel)
    · exact (e.holds .localY (yMont (keyX s)) (known rfl)).2
  have done := copy_effect y u e.regs.live
  have valid : (copyInput y base s).Valid := by
    cases y
    · exact regionSlice_valid (modulusTable base) 40 32 c.table.extent (by change 40 + 32 ≤ 104; decide)
    · exact c.work_valid.slot _
  have separate : ((work s).slot (copySlot y)).Disjoint (copyInput y base s) := by
    cases y
    · exact disjoint_subsets (c.storage_valid.slotDisjoint .pointZ _ c.stackTable c.outputTable)
        (fun _ h => h) (regionSlice_inside (modulusTable base) 40 32 c.table.extent (by change 40 + 32 ≤ 104; decide))
    · exact c.work_valid.disjoint (show Slot.pointY ≠ .localY by decide)
  have contents := copy_limbs_effect (byteView u.mem) (copyInput y base s) ((work s).slot (copySlot y))
    valid (c.work_valid.slot _) (by cases y <;> rfl) rfl separate
  refine ⟨c.block path (copy_checked y) site (c.copy_grants path e.regs y) done.live,?_,?_⟩
  · refine c.store_slot e ⟨done.stack.trans e.regs.stack,done.input.trans e.regs.input,
      done.output.trans e.regs.output,done.pool.trans e.regs.pool,done.tag.trans e.regs.tag,done.live⟩
      _ words _ bound num ?_
    rw [done.memory,target,source,contents]
  · rw [done.pc,site,BitVec.add_assoc]
    cases y <;> rfl

end Crypto.Secp256k1.LiftX.X86_64
