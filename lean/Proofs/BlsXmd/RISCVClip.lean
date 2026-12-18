import Proofs.BlsXmd.RISCVRoundHash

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

open Crypto.BlsXmd.ARM64 (append_byte trunc_nat read_word)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)
def remainderBytes (s : CPU) := s.reg 19#5 - s.reg 26#5

def portion (s : CPU) :=
  if (remainderBytes s).toNat < 32 then remainderBytes s else 32#64


def measured (s : CPU) :=
  let t := (s.put 28 (remainderBytes s)).put 5 32
  t.advance (if (remainderBytes s).toNat < 32 then 14 else 12)

def selected (s : CPU) :=
  let t := (s.put 28 (remainderBytes s)).put 5 32
  let t := if (remainderBytes s).toNat < 32 then t else t.put 28 32
  t.advance 14

def published (s : CPU) :=
  let t := (s.put 6 (s.reg 21#5+s.reg 26#5)).put 7 (s.reg 20#5+32)
  (t.put 26 (s.reg 26#5+s.reg 28#5)).advance 10

def clipped (s : CPU) := published (selected s)

def tested (s : CPU) := s.advance (if (s.reg 19#5).toNat ≤ (s.reg 26#5).toNat then 72 else 4)

def measureEvents (pc : Addr) : Events := [[.fetch pc 4],[.fetch (pc+4) 4],[.fetch (pc+8) 4]]
def publishEvents (pc : Addr) : Events := [[.fetch pc 4],[.fetch (pc+4) 4],[.fetch (pc+8) 2]]

theorem clip_step (s : CPU) : execute clip s = measured s := by
  simp (config := {decide := true}) [execute,clip,br,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,BitVec.ult,measured,remainderBytes]
  split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

theorem clip_events (s : CPU) : observations clip s = measureEvents s.pc := by
  simp (config := {decide := true}) [observations,clip,br,li,measureEvents,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem full_step (s : CPU) (h : ¬ (remainderBytes s).toNat < 32) :
    execute fullBlock (measured s) = selected s := by
  simp (config := {decide := true}) [execute,fullBlock,mov,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,measured,selected,h]
  simp [CPU.advance,CPU.put,BitVec.add_assoc]

theorem publish_step (s : CPU) : execute publish s = published s := by
  simp (config := {decide := true}) [execute,publish,add,published,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,BitVec.add_assoc]

theorem publish_events (s : CPU) : observations publish s = publishEvents s.pc := by
  simp (config := {decide := true}) [observations,publish,add,publishEvents,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]


theorem done_step (s : CPU) : execute [done] s = tested s := by
  simp (config := {decide := true}) [execute,done,br,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,BitVec.ult,tested]
  split <;> rfl

theorem portion_eq (s : CPU) (n i : Nat) (valid : n ≤ maxLength) (active : i < rounds n)
    (length : s.reg 19#5 = BitVec.ofNat 64 n)
    (progress : s.reg 26#5 = BitVec.ofNat 64 (written n i)) :
    portion s = BitVec.ofNat 64 (amount n i) := by
  have atMost : written n i ≤ n := Nat.min_le_left _ _
  have pos := position n i active
  unfold maxLength at valid
  have rem : remainderBytes s = BitVec.ofNat 64 (n-32* i) := by
    rw [remainderBytes,length,progress,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) atMost,pos]
  rw [portion,rem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),amount]
  split
  next lt => rw [Nat.min_eq_left (by omega)]
  next ge => rw [Nat.min_eq_right (by omega)]

theorem clip_progress (s : CPU) (n i : Nat) (valid : n ≤ maxLength) (active : i < rounds n)
    (length : s.reg 19#5 = BitVec.ofNat 64 n)
    (progress : s.reg 26#5 = BitVec.ofNat 64 (written n i)) :
    (clipped s).reg 28#5 = BitVec.ofNat 64 (amount n i) ∧
    (clipped s).reg 6#5 = addr (s.reg 21#5) (written n i) ∧
    (clipped s).reg 7#5 = s.reg 20#5 + 32#64 ∧
    (clipped s).reg 26#5 = BitVec.ofNat 64 (written n (i+1)) := by
  have take := portion_eq s n i valid active length progress
  have pos : s.reg 26#5 + portion s = BitVec.ofNat 64 (written n (i+1)) := by
    rw [progress,take,← BitVec.ofNat_add,copy_count]
  rw [← pos,← take]
  by_cases b : (remainderBytes s).toNat < 32
  all_goals simp (config := {decide := true}) [clipped,published,selected,portion,b,addr,progress]

theorem continue_pc (s : CPU) (n i : Nat) (valid : n ≤ maxLength)
    (length : s.reg 19#5 = BitVec.ofNat 64 n)
    (progress : s.reg 26#5 = BitVec.ofNat 64 (written n (i+1))) :
    (tested s).pc = s.pc + if i+1 < rounds n then 4#64 else 72#64 := by
  unfold maxLength at valid
  have small : written n (i+1) ≤ n := Nat.min_le_left _ _
  rw [tested,pc_advance]
  rw [length,progress,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt (by omega)]
  have := advance_iff n i
  split <;> split <;> first | rfl | omega

#print axioms clip_step
#print axioms clip_events
#print axioms full_step
#print axioms publish_step
#print axioms publish_events
#print axioms done_step
#print axioms portion_eq
#print axioms clip_progress
#print axioms continue_pc

end Crypto.BlsXmd.RISCV64
