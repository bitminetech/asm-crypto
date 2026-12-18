import Proofs.BlsXmd.RISCVXor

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
def mixCode : Nat → List Op
  | 0 => []
  | n+1 => mixCode n ++ xorAt (BitVec.ofNat 64 (8*n))

def mixTrace (pc digest dest : Addr) : Nat → Events
  | 0 => []
  | i+1 => mixTrace pc digest dest i ++ xorEvents (addr pc (16* i))
      (addr digest (8* i)) (digest + (BitVec.ofNat 64 (8* i) + 32)) (addr dest (8* i))

structure XorRights (s : CPU) : Prop where
  apart : ∀ i < 64, 32 ≤ (addr (s.reg 20#5) i - s.reg 24#5).toNat

structure Mixed (s t : CPU) (i : Nat) : Prop where
  mem : t.mem = writeWords s.mem (s.reg 24#5) (mixedWord s) i
  other : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → t.reg r = s.reg r
  pc : t.pc = addr s.pc (16* i)

theorem Mixed.input (prev : Mixed s t i) (rights : XorRights s) (small : i < 4)
    (j : Nat) (limit : j+8 ≤ 64) :
    t.mem.read64 (addr (s.reg 20#5) j) = s.mem.read64 (addr (s.reg 20#5) j) := by
  apply read64_eq_of_cells
  intro k
  rw [prev.mem,addr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by omega : 8* i ≤ 32)
    (rights.apart _ (by have := k.isLt;omega)))

theorem Mixed.eval (prev : Mixed s t i) (rights : XorRights s) (small : i < 4) :
    combined t (BitVec.ofNat 64 (8* i)) = mixedWord s i := by
  have src := prev.other 20#5 (by decide) (by decide)
  have right := prev.input rights small (8* i+32) (by omega)
  rw [addr,BitVec.ofNat_add] at right
  unfold mixedWord combined firstWord lastWord
  rw [src]
  exact congrArg₂ (· ^^^ ·) (prev.input rights small (8* i) (by omega)) right

theorem Mixed.step (prev : Mixed s t i) (rights : XorRights s) (small : i < 4) :
    Mixed s (mixed t (BitVec.ofNat 64 (8* i))) (i+1) := by
  refine ⟨?_,?_,?_⟩
  · change t.mem.write64 (t.reg 24#5 + _) _ = _
    rw [writeWords,prev.other 24#5 (by decide) (by decide),prev.eval rights small,prev.mem]
  · intro r a b
    rw [← prev.other r a b]
    by_cases h : r = 0#5
    · subst r;rfl
    simp [mixed,h,a,b]
  · change t.pc + 16 = _
    rw [prev.pc,addr,addr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    rfl

theorem mix_run (rights : XorRights s) (n : Nat) (small : n ≤ 4) :
    Mixed s (execute (mixCode n) s) n ∧
    observations (mixCode n) s = mixTrace s.pc (s.reg 20#5) (s.reg 24#5) n := by
  induction n with
  | zero =>
    refine ⟨⟨rfl,fun _ _ _ => rfl,?_⟩,rfl⟩
    simp [mixCode,execute,addr]
  | succ i ih =>
    obtain ⟨prev,events⟩ := ih (by omega)
    rw [mixCode,execute_append,xor_step,observations_append,xor_events,events,
      prev.pc,prev.other 20#5 (by decide) (by decide),prev.other 24#5 (by decide) (by decide)]
    exact ⟨prev.step rights small,rfl⟩

theorem mix_bytes (rights : XorRights s) (seed suffix : ByteArray) (i : Nat)
    (size : seed.size = 32) (first : Holds s.mem (s.reg 20#5) seed)
    (digest : Holds s.mem (s.reg 20#5+32#64)
      (EthLib.Cryptography.Hash.Sha256.hash (preimage seed suffix i))) :
    Holds (execute (mixCode 4) s).mem (s.reg 24#5) (previous seed suffix (i+1)) := by
  rw [(mix_run rights 4 (by decide)).1.mem,previous,chunk_hash]
  exact mixed_bytes _ _ _ size (hash_size _) first digest

#print axioms Mixed.input
#print axioms Mixed.eval
#print axioms Mixed.step
#print axioms mix_run
#print axioms mix_bytes

end Crypto.BlsXmd.RISCV64
