import Proofs.BlsXmd.RISCVFill

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_scope
  restricted_read64 restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint)
open Crypto.BlsXmd.ARM64 (part_mem part_byte Same)

open Crypto.BlsXmd.ARM64 (addr_aligned)
open Crypto.RISCV64 (entryStack)



variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat} {dst : Bool}
  {site : HashSite} {events trace : Events} {a : ByteArray}

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (execute_append observations_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data read_slice)
variable {seed : Bool}


def Plan.wordLog (p : Plan c) (seed : Bool) : Nat → Events
  | 0 => wordInitEvents seed (addr c.base (startPC seed))
  | i+1 => p.wordLog seed i ++ wordEvents seed (addr c.base (wordPC seed))
      (addr p.buf (8* i)) (addr p.data (8* i))

theorem word_exact (image : Image) (seed : Bool) :
    fragmentAt image (startPC seed) (wordStart seed) = true ∧
    fragmentAt image (wordPC seed) (wordCode seed) = true := by
  cases seed with
  | true => exact ⟨(first_exact image).1,(first_exact image).2.1⟩
  | false => exact ⟨(seed_exact image).1,(seed_exact image).2.1⟩

theorem Filled.next (f : Filled p seed s t i) (g : Stable p s) (hi : i < countWords seed)
    (loaded : c.Ready t) :
    c.Local t (wordEvents seed (addr c.base (wordPC seed))
      (addr p.buf (8* i)) (addr p.data (8* i))) (wordNext seed t) := by
  have pc := f.pc
  rw [if_neg (by omega : i ≠ countWords seed),Nat.add_zero] at pc
  have obs := word_events seed t
  rw [pc,f.dest] at obs
  have eq : wordEvents seed (addr c.base (wordPC seed)) (t.reg 29#5) (addr p.data (8* i)) =
      wordEvents seed (addr c.base (wordPC seed)) (addr p.buf (8* i)) (addr p.data (8* i)) := by
    cases seed with
    | false => rfl
    | true => rw [f.src rfl]
  rw [eq] at obs
  refine fragment (word_exact c.image seed).2 pc loaded (word_step seed t) obs ?_
  have cap := p.bound
  have bound := (word_limit seed).2
  have rights := (f.stable g).rights
  have read := rights.load p.window.valid (fun q h => .inr (p.window.workHeld q h))
  have write := rights.store p.window.valid p.window.workHeld
  rw [p.data_plus,p.buf_plus]
  intro e hit
  have mem : e = .read (addr p.work.base (8+8* i)) .double ∨
      e = .write (addr p.work.base (368+8* i)) .double := by
    cases seed <;> simp [wordEvents,accesses] at hit <;> simp [hit]
  rcases mem with rfl | rfl
  all_goals simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
  all_goals refine ⟨addr_aligned _ _ p.window.aligned (by omega),?_⟩
  · exact read _ 8 (by omega)
  · exact write _ 8 (by omega)

theorem Stable.fill (h : Stable p s) (seed : Bool) (pc : s.pc = addr c.base (startPC seed))
    (loaded : c.Ready s) (i : Nat) (hi : i ≤ countWords seed) :
    ∃ t, c.Local s (p.wordLog seed i) t ∧ Filled p seed s t i := by
  induction i with
  | zero =>
    have obs := init_events seed s
    rw [pc] at obs
    refine ⟨wordInit seed s,fragment (word_exact c.image seed).1 pc loaded (init_step _ _) obs ?_,
      Filled.init h seed pc⟩
    intro e hit
    cases seed <;> change e ∈ ([] : List Access) at hit <;> contradiction
  | succ i ih =>
    obtain ⟨t,path,f⟩ := ih (by omega)
    exact ⟨_,path.append (f.next h hi (loaded.keep path)),f.step hi⟩

theorem Filled.frame (f : Filled p seed s t (countWords seed)) : Frame p s t := by
  have plain : Plain s t := by constructor <;> apply f.other <;> decide
  have cap := p.bound
  have bound := word_limit seed
  exact plain.work f.writes (by omega)

#print axioms word_exact
#print axioms Filled.next
#print axioms Stable.fill
#print axioms Filled.frame

end Crypto.BlsXmd.RISCV64
