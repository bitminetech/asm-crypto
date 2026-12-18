import Proofs.BlsXmd.RISCVFrame
import Proofs.Poly1305.RISCV64BlocksTrace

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
def firstWord (s : CPU) (off : Addr) := s.mem.read64 (s.reg 20#5+off)
def lastWord (s : CPU) (off : Addr) := s.mem.read64 (s.reg 20#5+(off+32))
def combined (s : CPU) (off : Addr) := firstWord s off ^^^ lastWord s off


def mixed (s : CPU) (off : Addr) : CPU :=
  let t := ((s.put 5 (firstWord s off)).put 6 (lastWord s off)).put 5 (combined s off)
  (t.write (s.mem.write64 (s.reg 24#5+off) (combined s off))).advance 16

def xorEvents (pc left right out : Addr) : Events :=
  [[.fetch pc 4,.read left .double],[.fetch (pc+4) 4,.read right .double],
    [.fetch (pc+8) 4],[.fetch (pc+12) 4,.write out .double]]

theorem xor_step (off : Addr) (s : CPU) : execute (xorAt off) s = mixed s off := by
  simp (config := {decide := true}) [execute,xorAt,ld,sd,mixed,combined,firstWord,lastWord,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,CPU.write,BitVec.add_assoc]

theorem xor_events (off : Addr) (s : CPU) : observations (xorAt off) s = xorEvents s.pc (s.reg 20#5+off) (s.reg 20#5+(off+32)) (s.reg 24#5+off) := by
  simp (config := {decide := true}) [observations,xorAt,ld,sd,xorEvents,Crypto.HMACSHA256.RISCV64.Op.width,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

def mixedWord (s : CPU) (i : Nat) := combined s (BitVec.ofNat 64 (8* i))

theorem mixed_bytes (s : CPU) (a b : ByteArray) (sa : a.size = 32) (sb : b.size = 32)
    (left : Holds s.mem (s.reg 20#5) a)
    (right : Holds s.mem (s.reg 20#5+32#64) b) :
    Holds (writeWords s.mem (s.reg 24#5) (mixedWord s) 4) (s.reg 24#5)
      (EthLib.Cryptography.Bls.HashToCurve.strxor a b) := by
  intro i
  have hi : i.val < 32 := Nat.lt_of_lt_of_le i.isLt (by rw [xor_size,sa,sb];decide)
  let j := i.val / 8
  let k : Fin 8 := ⟨i.val % 8,by omega⟩
  have atByte : 8* j + k.val = i.val := by dsimp [j,k];omega
  have small : j < 4 := by unfold j;omega
  have second : WordAt b (8* j) (lastWord s (BitVec.ofNat 64 (8* j))) := by
    unfold lastWord
    rw [BitVec.add_comm (BitVec.ofNat 64 (8* j)),← BitVec.add_assoc]
    exact right.word _ (by omega)
  have w : WordAt (EthLib.Cryptography.Bls.HashToCurve.strxor a b) (8* j) (mixedWord s j) :=
    xor_word (left.word _ (by omega)) second
  obtain ⟨_,same⟩ := w k.val k.isLt
  have output := writeWords_byte s.mem (s.reg 24#5) (mixedWord s) 4 j k small (by decide)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,atByte] at output
  rw [addr,output,same]
  simp only [atByte]

#print axioms xor_step
#print axioms xor_events
#print axioms mixed_bytes

end Crypto.BlsXmd.RISCV64
