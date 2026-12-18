import Proofs.BlsXmd.RISCVPrefix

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


def loadPair (k : Addr) := [ld 6 5 k,sd 6 24 k]
def endPair := [lbu 6 5 16,sb 6 24 16,add 6 24 17,mov 28 23]
def pairState (k : Addr) (s : CPU) :=
  let a := s.mem.read64 (s.reg 5#5+k)
  ((s.put 6 a).write (s.mem.write64 (s.reg 24#5+k) a)).advance 8

def finalState (s : CPU) :=
  let b := s.mem.read8 (s.reg 5#5+16)
  let t := (s.put 6 (b.zeroExtend 64)).write (s.mem.write8 (s.reg 24#5+16) b)
  ((t.put 6 (s.reg 24#5+17)).put 28 (s.reg 23#5)).advance 14

theorem load_code : loadPrefix = loadPair 0 ++ loadPair 8 ++ endPair := rfl

theorem pair_step (k : Addr) (s : CPU) : execute (loadPair k) s = pairState k s := by
  simp (config := {decide := true}) [execute,loadPair,pairState,ld,sd,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,CPU.write,BitVec.add_assoc]

theorem final_step (s : CPU) : execute endPair s = finalState s := by
  simp (config := {decide := true}) [execute,endPair,finalState,add,lbu,sb,mov,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,CPU.write,BitVec.add_assoc]


def prefixResult (s : CPU) := finalState (pairState 8 (pairState 0 (literalCPU s)))

theorem prefix_step (s : CPU) : execute longTag s = prefixResult s := by
  simp only [long_code,execute_append,literal_step,load_code,pair_step,final_step,prefixResult]

theorem pair_mem (s : CPU) (k : Addr) : (pairState k s).mem =
    s.mem.write64 (s.reg 24#5+k) (s.mem.read64 (s.reg 5#5+k)) := rfl

theorem pair_src (s : CPU) (k : Addr) : (pairState k s).reg 5#5 = s.reg 5#5 := by
  simp (config := {decide := true}) [pairState]

theorem pair_dst (s : CPU) (k : Addr) : (pairState k s).reg 24#5 = s.reg 24#5 := by
  simp (config := {decide := true}) [pairState]

theorem final_mem (s : CPU) : (finalState s).mem =
    s.mem.write8 (s.reg 24#5+16) (s.mem.read8 (s.reg 5#5+16)) := rfl

theorem literal_mem (s : CPU) : (literalCPU s).mem = s.mem := rfl

theorem literal_src (s : CPU) : (literalCPU s).reg 5#5 = s.pc+32550 := by
  simp (config := {decide := true}) [literalCPU]

theorem literal_dst (s : CPU) : (literalCPU s).reg 24#5 = s.reg 24#5 := by
  simp (config := {decide := true}) [literalCPU]

#print axioms load_code
#print axioms pair_step
#print axioms final_step
#print axioms prefix_step
#print axioms pair_mem
#print axioms pair_src
#print axioms pair_dst
#print axioms final_mem
#print axioms literal_mem
#print axioms literal_src
#print axioms literal_dst

end Crypto.BlsXmd.RISCV64
