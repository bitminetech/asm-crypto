import Proofs.BlsXmd.RISCVSeal

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 180000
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

open Crypto.BlsXmd.ARM64 (append_byte read_word)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
variable {msg : Input p p.msg} {dst : Input p p.dst}


open Crypto.BlsXmd.ARM64 (transfer_frame transfer_read pair_words)

def prefixState (s : CPU) :=
  let p := s.pc + 32550
  let q := s.reg 24#5
  let t := (s.put 5 (s.pc+32768)).put 5 p
  let m := s.mem.write64 q (s.mem.read64 p)
  let t := (t.put 6 (s.mem.read64 p)).write m
  let mid := m.write64 (q+8) (s.mem.read64 (p+8))
  let t := (t.put 6 (s.mem.read64 (p+8))).write mid
  let b := mid.read8 (p+16)
  let t := (t.put 6 (b.zeroExtend 64)).write (mid.write8 (q+16) b)
  ((t.put 6 (q+17)).put 28 (s.reg 23#5)).advance 38

def prefixEvents (s : CPU) : Events :=
  [[.fetch s.pc 4],[.fetch (s.pc+4) 4],
   [.fetch (s.pc+8) 4,.read (s.pc+32550) .double],[.fetch (s.pc+12) 4,.write (s.reg 24#5) .double],
   [.fetch (s.pc+16) 4,.read (s.pc+32558) .double],[.fetch (s.pc+20) 4,.write (s.reg 24#5+8) .double],
   [.fetch (s.pc+24) 4,.read (s.pc+32566) .byte],[.fetch (s.pc+28) 4,.write (s.reg 24#5+16) .byte],
   [.fetch (s.pc+32) 4],[.fetch (s.pc+36) 2]]

def literalCode := [ins (.auipc 5 32768),add 5 5 (-218)]
def literalCPU (s : CPU) := ((s.put 5 (s.pc+32768)).put 5 (s.pc+32550)).advance 8

theorem literal_step (s : CPU) : execute literalCode s = literalCPU s := by
  simp (config := {decide := true}) [literalCode,execute,ins,add,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    literalCPU,BitVec.add_assoc]
  all_goals simp [CPU.advance,CPU.put,BitVec.add_assoc]

theorem literal_events (s : CPU) : observations literalCode s =
    [[.fetch s.pc 4],[.fetch (s.pc+4) 4]] := by rfl

def loadPrefix := [ld 6 5 0,sd 6 24 0,ld 6 5 8,sd 6 24 8,
  lbu 6 5 16,sb 6 24 16,add 6 24 17,mov 28 23]

theorem long_code : longTag = literalCode ++ loadPrefix := rfl

def loadPrefixEvents (s : CPU) : Events :=
  [[.fetch s.pc 4,.read (s.reg 5#5) .double],[.fetch (s.pc+4) 4,.write (s.reg 24#5) .double],
   [.fetch (s.pc+8) 4,.read (s.reg 5#5+8) .double],[.fetch (s.pc+12) 4,.write (s.reg 24#5+8) .double],
   [.fetch (s.pc+16) 4,.read (s.reg 5#5+16) .byte],[.fetch (s.pc+20) 4,.write (s.reg 24#5+16) .byte],
   [.fetch (s.pc+24) 4],[.fetch (s.pc+28) 2]]

theorem prefix_memory (s : CPU) :
    let src := s.pc + 32550
    let dst := s.reg 24#5
    let mid := transfer s.mem src dst 2
    (prefixState s).mem = mid.write8 (dst+16) (mid.read8 (src+16)) := by
  dsimp only
  simp only [← pair_words,prefixState,CPU.advance,CPU.write,CPU.put]

theorem prefix_data (s : CPU) (data : Holds s.mem (s.pc+32550) oversizeDstPrefix)
    (apart : ∀ j < 16, s.pc+32550+16 ≠ addr (s.reg 24#5) j) :
    Holds (prefixState s).mem (s.reg 24#5) oversizeDstPrefix := by
  let p := s.pc+32550
  let q := s.reg 24#5
  have last : (transfer s.mem p q 2).read8 (p+16) = s.mem.read8 (p+16) := by
    unfold Arm64.Memory.read8
    rw [(transfer_frame s.mem p q 2).cells _ apart]
  intro i
  have hi : i.val < 17 := i.isLt
  rw [prefix_memory,read8_write8,← data i]
  by_cases endByte : i.val = 16
  · rw [endByte,if_pos (by rfl)]
    exact last
  · have apart' : addr (s.reg 24#5) i.val ≠ s.reg 24#5 + 16 :=
      addr_ne q (show i.val < 16 by omega) (by decide)
    rw [if_neg apart']
    exact transfer_read s.mem p q 2 (by decide) _ (by omega)

#print axioms literal_step
#print axioms literal_events
#print axioms long_code
#print axioms prefix_memory
#print axioms prefix_data

end Crypto.BlsXmd.RISCV64
