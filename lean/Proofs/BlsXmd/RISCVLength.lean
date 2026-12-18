import Proofs.BlsXmd.RISCVSeedHash
import Proofs.BlsXmd.ARMTransfer
import Proofs.BlsXmd.ARMLength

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


open Crypto.BlsXmd.ARM64 (zeroBlock withLength length_size triple_frame triple_data trunc_nat)
open Crypto.Reference (ByteList)

def putLenState (s : CPU) :=
  let x := s.reg 19#5 >>> (8 : Nat)
  let m := ((s.mem.write8 (s.reg 6#5) (x.truncate 8)).write8
    (s.reg 6#5+1) ((s.reg 19#5).truncate 8)).write8 (s.reg 6#5+2) 0#8
  let t := ((s.put 5 x).write m).put 6 (s.reg 6#5+3)
  ((t.put 7 (s.reg 20#5+64)).put 28 (m.read64 (s.reg 20#5+328))).advance 26

def putLenEvents (s : CPU) : Events :=
  [[.fetch s.pc 4],[.fetch (s.pc+4) 4,.write (s.reg 6#5) .byte],
    [.fetch (s.pc+8) 4,.write (s.reg 6#5+1) .byte],[.fetch (s.pc+12) 4,.write (s.reg 6#5+2) .byte],
    [.fetch (s.pc+16) 2],[.fetch (s.pc+18) 4],[.fetch (s.pc+22) 4,.read (s.reg 20#5+328) .double]]

theorem putLen_step (s : CPU) : execute putLength s = putLenState s := by
  simp (config := {decide := true}) [execute,putLength,putLenState,suffix,ld,sb,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,CPU.write,BitVec.add_assoc]

theorem putLen_events (s : CPU) : observations putLength s = putLenEvents s := by
  simp (config := {decide := true}) [observations,putLength,putLenEvents,suffix,ld,sb,add,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]


theorem length_high_byte (n : Nat) (small : n ≤ maxLength) :
    (BitVec.ofNat 64 n >>> (8 : Nat)).truncate 8 = (UInt8.ofNat (n/256)).toBitVec := by
  unfold maxLength at small
  have byte := high_byte (BitVec.ofNat 64 n)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at byte
  rw [← byte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]

theorem put_length (s : CPU) (n : Nat) (small : n ≤ maxLength)
    (length : s.reg 19#5 = BitVec.ofNat 64 n) :
    Writes s.mem (putLenState s).mem (s.reg 6#5) 3 ∧
    Holds (putLenState s).mem (s.reg 6#5)
      (ByteArray.mk #[UInt8.ofNat (n/256),UInt8.ofNat n,0]) := by
  have mem : (putLenState s).mem =
      ((s.mem.write8 (s.reg 6#5) ((s.reg 19#5 >>> (8 : Nat)).truncate 8)).write8
        (s.reg 6#5+1) ((s.reg 19#5).truncate 8)).write8 (s.reg 6#5+2) 0#8 := rfl
  rw [mem,length,length_high_byte n small,trunc_nat]
  exact ⟨triple_frame _ _ _ _ 0,triple_data _ _ _ _ 0⟩

theorem length_data (s : CPU) (m : ByteArray) (p : Addr) (n : Nat)
    (small : n ≤ maxLength) (bound : m.size+67 ≤ 2^64)
    (length : s.reg 19#5 = BitVec.ofNat 64 n)
    (cursor : s.reg 6#5 = addr p (64+m.size))
    (payload : Holds s.mem p (zeroBlock ++ m)) :
    Holds (putLenState s).mem p (withLength m n) := by
  have size : (zeroBlock ++ m).size = 64+m.size := by rw [ByteArray.size_append];rfl
  obtain ⟨w,v⟩ := put_length s n small length
  rw [cursor] at w v
  exact (w.before payload size.le (by omega)).append (by rw [size];exact v)

#print axioms putLen_step
#print axioms putLen_events
#print axioms length_high_byte
#print axioms put_length
#print axioms length_data

end Crypto.BlsXmd.RISCV64
