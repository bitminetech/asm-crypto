import Proofs.BlsXmd.RISCVLoad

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

open Crypto.BlsXmd.ARM64 (append_byte read_word)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
variable {msg : Input p p.msg} {dst : Input p p.dst}


open Crypto.BlsXmd.ARM64 (transfer_frame transfer_read pair_words)

def afterRead (m : Memory) (p q a : Addr) :=
  let m := m.write64 (q+8) a
  m.write8 (q+16) (m.read8 (p+16))

def copiedPrefix (m : Memory) (p q : Addr) :=
  let t := m.write64 q (m.read64 p)
  afterRead t p q (t.read64 (p+8))

theorem prefix_effect (s : CPU) :
    (prefixResult s).mem = copiedPrefix s.mem (s.pc+32550) (s.reg 24#5) := by
  simp only [prefixResult,final_mem,pair_src,pair_dst,pair_mem,literal_src,literal_dst,literal_mem,
    show (0 : Addr) = 0#64 by rfl,BitVec.add_zero,copiedPrefix,afterRead]

theorem prefix_result (s : CPU)
    (second : (s.mem.write64 (s.reg 24#5) (s.mem.read64 (s.pc+32550))).read64 (s.pc+32550+8)
      = s.mem.read64 (s.pc+32550+8)) : (prefixResult s).mem = (prefixState s).mem := by
  let mid := s.mem.write64 (s.reg 24#5) (s.mem.read64 (s.pc+32550))
  refine (prefix_effect s).trans (Eq.trans (congrArg (afterRead mid (s.pc+32550) (s.reg 24#5)) second) ?_)
  simp only [afterRead,prefix_memory,← pair_words,mid]

theorem prefix_other (s : CPU) (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) (d : r ≠ 28#5) :
    (prefixResult s).reg r = s.reg r := by
  by_cases z : r = 0#5
  · subst r;rfl
  simp [prefixResult,finalState,pairState,literalCPU,z,a,b,d]

theorem final_fields (s : CPU) : (finalState s).reg 6#5 = s.reg 24#5+17 ∧
    (finalState s).reg 28#5 = s.reg 23#5 ∧ (finalState s).pc = s.pc+14 := by
  simp (config := {decide := true}) [finalState]

theorem pair_len (s : CPU) (k : Addr) : (pairState k s).reg 23#5 = s.reg 23#5 := by
  simp (config := {decide := true}) [pairState]
theorem pair_pc (s : CPU) (k : Addr) : (pairState k s).pc = s.pc+8 := rfl
theorem literal_len (s : CPU) : (literalCPU s).reg 23#5 = s.reg 23#5 := by
  simp (config := {decide := true}) [literalCPU]
theorem literal_pc (s : CPU) : (literalCPU s).pc = s.pc+8 := rfl

theorem prefix_cursor (s : CPU) : (prefixResult s).reg 6#5 = s.reg 24#5+17 ∧
    (prefixResult s).reg 28#5 = s.reg 23#5 ∧ (prefixResult s).pc = s.pc+38 := by
  obtain ⟨a,b,d⟩ := final_fields (pairState 8 (pairState 0 (literalCPU s)))
  simp only [pair_dst,literal_dst] at a
  simp only [pair_len,literal_len] at b
  simp only [pair_pc,literal_pc,BitVec.add_assoc] at d
  exact ⟨a,b,d⟩

#print axioms prefix_effect
#print axioms prefix_result
#print axioms prefix_other
#print axioms final_fields
#print axioms pair_len
#print axioms pair_pc
#print axioms literal_len
#print axioms literal_pc
#print axioms prefix_cursor

end Crypto.BlsXmd.RISCV64
