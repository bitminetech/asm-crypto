import Proofs.BlsXmd.RISCVBody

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


open Crypto.HMACSHA256.ARM64 (writeWords_word)

def argState (s : CPU) :=
  let len := s.mem.read64 (s.reg 12#5)
  let t := (s.put 9 (s.reg 10#5)).put 19 len
  let t := ((t.put 20 (s.reg 13#5+8)).put 21 (s.reg 14#5+24)).put 5 24
  let m := s.mem.write64 (s.reg 14#5+8) 24
  ((t.write m).write (m.write64 (s.reg 14#5+16) len)).advance 24

def argEvents (s : CPU) : Events :=
  [[.fetch s.pc 2],[.fetch (s.pc+2) 4,.read (s.reg 12#5) .double],
    [.fetch (s.pc+6) 4],[.fetch (s.pc+10) 4],[.fetch (s.pc+14) 2],
    [.fetch (s.pc+16) 4,.write (s.reg 14#5+8) .double],[.fetch (s.pc+20) 4,.write (s.reg 14#5+16) .double]]

def tagEnd (s : CPU) :=
  s.pc + if (s.mem.read64 (s.reg 11#5+16)).toNat ≤ 255 then 122#64 else 22#64

def tagRegs (s : CPU) :=
  let off := s.mem.read64 (s.reg 11#5+8)
  let t := (s.put 22 off).put 23 (s.mem.read64 (s.reg 11#5+16))
  ((t.put 22 (off+s.reg 11#5)).put 24 (s.reg 20#5+360)).put 5 255

def tagTestState (s : CPU) := setPc (tagRegs s) (tagEnd s)
def tagTestEvents (s : CPU) : Events :=
  [[.fetch s.pc 4,.read (s.reg 11#5+8) .double],[.fetch (s.pc+4) 4,.read (s.reg 11#5+16) .double],
    [.fetch (s.pc+8) 2],[.fetch (s.pc+10) 4],[.fetch (s.pc+14) 4],[.fetch (s.pc+18) 4]]

theorem arg_step (s : CPU) : execute arguments s = argState s := by
  simp (config := {decide := true}) [execute,arguments,argState,mov,ld,add,li,sd,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals simp [CPU.advance,CPU.put,CPU.write,BitVec.add_assoc,show s.reg 0#5 = 0#64 from rfl]

theorem arg_events (s : CPU) : observations arguments s = argEvents s := by
  simp (config := {decide := true}) [observations,arguments,argEvents,mov,ld,add,li,sd,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem tagTest_step (s : CPU) : execute testTag s = tagTestState s := by
  simp (config := {decide := true}) [execute,testTag,tagTestState,tagRegs,tagEnd,setPc,Branch.taken,BitVec.ult,ld,add,li,br,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.store,Width.load]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

theorem tagTest_events (s : CPU) : observations testTag s = tagTestEvents s := by
  simp (config := {decide := true}) [observations,testTag,tagTestEvents,ld,add,li,br,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms arg_step
#print axioms arg_events
#print axioms tagTest_step
#print axioms tagTest_events

end Crypto.BlsXmd.RISCV64
