import Proofs.BlsXmd.RISCVWord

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


def Plan.words (p : Plan c) (seed : Bool) (m : Memory) (i : Nat) :=
  if seed then m.read64 (addr p.buf (8* i)) else 0#64

structure Filled (p : Plan c) (seed : Bool) (s t : CPU) (i : Nat) : Prop where
  mem : t.mem = writeWords s.mem p.data (p.words seed s.mem) i
  other : ∀ r : Reg, r ≠ 7#5 → r ≠ 28#5 → r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r
  src : seed = true → t.reg 29#5 = addr p.buf (8* i)
  dest : t.reg 30#5 = addr p.data (8* i)
  count : t.reg 7#5 = BitVec.ofNat 64 (countWords seed - i)
  pc : t.pc = addr c.base (wordPC seed + if i = countWords seed then wordWidth seed else 0)

theorem word_limit (seed : Bool) : 0 < countWords seed ∧ countWords seed ≤ 8 := by
  cases seed <;> decide

theorem Filled.init (h : Stable p s) (seed : Bool) (pc : s.pc = addr c.base (startPC seed)) :
    Filled p seed s (wordInit seed s) 0 := by
  cases seed <;> refine ⟨rfl,?_,?_,?_,?_,?_⟩
  all_goals try
    intro r a b d e
    by_cases z : r = 0#5
    · subst r;rfl
    simp [wordInit,z,a,d,e]
  all_goals simp (config := {decide := true}) [wordInit,addr,countWords,h.work,h.data,pc,
    wordPC,startPC,BitVec.add_assoc]
  exact p.buf_data

theorem Filled.writes (f : Filled p seed s t i) :
    Writes s.mem t.mem (addr p.work.base 368) (8* i) := by
  rw [f.mem];exact Writes.words _ _ _ _

theorem Filled.stable (f : Filled p seed s t i) (h : Stable p s) : Stable p t := by
  refine ⟨?_,?_,?_,?_,?_,h.rights.keep f.writes⟩
  all_goals apply (f.other _ (by decide) (by decide) (by decide) (by decide)).trans
  all_goals first | exact h.stack | exact h.len | exact h.work | exact h.output | exact h.data

theorem Filled.value (f : Filled p seed s t i) (hi : i < countWords seed) :
    wordData seed t = p.words seed s.mem i := by
  cases seed with
  | false => rfl
  | true =>
    have bound := (word_limit true).2
    simp only [wordData,Plan.words,if_true,f.src rfl,p.buf_plus]
    exact f.writes.word_away (by omega) (by omega) (by omega)

theorem Filled.step (f : Filled p seed s t i) (hi : i < countWords seed) :
    Filled p seed s (wordNext seed t) (i+1) := by
  have bound := (word_limit seed).2
  have val := f.value hi
  have count : t.reg 7#5 - 1#64 = BitVec.ofNat 64 (countWords seed - (i+1)) := by
    rw [f.count,← show BitVec.ofNat 64 1 = 1#64 from rfl,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),Nat.sub_sub]
  have last : t.reg 7#5 = 1#64 ↔ i+1 = countWords seed := by
    rw [f.count,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change countWords seed - i = 1 ↔ _
    omega
  have next (a : Addr) : addr a (8* i) + 8#64 = addr a (8*(i+1)) := by
    rw [Nat.mul_succ,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]
  constructor
  · have m : (wordNext seed t).mem = t.mem.write64 (t.reg 30#5) (wordData seed t) := by
      cases seed <;> rfl
    rw [m,val,f.dest,f.mem,writeWords]
    rfl
  · intro r a b d e
    rw [← f.other r a b d e]
    by_cases z : r = 0#5
    · subst r;rfl
    cases seed <;> simp [wordNext,z,a,b,d,e]
  · intro yes
    subst seed
    simp (config := {decide := true}) [wordNext,f.src rfl,next]
  · cases seed <;> simp (config := {decide := true}) [wordNext,f.dest,next]
  · cases seed <;> simp (config := {decide := true}) [wordNext,count]
  · have pc : (wordNext seed t).pc = t.pc +
        BitVec.ofNat 64 (if t.reg 7#5 = 1#64 then wordWidth seed else 0) := by cases seed <;> rfl
    simp only [pc,last,f.pc,if_neg (by omega : i ≠ countWords seed),Nat.add_zero,addr,addr,
      BitVec.ofNat_add,BitVec.add_assoc]

#print axioms word_limit
#print axioms Filled.init
#print axioms Filled.writes
#print axioms Filled.stable
#print axioms Filled.value
#print axioms Filled.step

end Crypto.BlsXmd.RISCV64
