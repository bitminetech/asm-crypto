import Proofs.BlsXmd.RISCVSeedHash
import Proofs.BlsXmd.ARMTransfer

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


def countWords (seed : Bool) := if seed then 4 else 8
def wordPC (seed : Bool) := if seed then 358 else 222
def wordWidth (seed : Bool) := if seed then 18 else 12
def wordCode (seed : Bool) := if seed then seedWord else zeroWord
def wordStart (seed : Bool) := if seed then beginSeed else beginZero
def startPC (seed : Bool) := if seed then 350 else 218

def wordInit (seed : Bool) (s : CPU) :=
  if seed then
    (((s.put 29 (s.reg 20#5)).put 30 (s.reg 20#5+360)).put 7 4).advance 8
  else ((s.put 30 (s.reg 24#5)).put 7 8).advance 4

def wordInitEvents (seed : Bool) (pc : Addr) : Events :=
  if seed then [[.fetch pc 2],[.fetch (pc+2) 4],[.fetch (pc+6) 2]]
  else [[.fetch pc 2],[.fetch (pc+2) 2]]

def wordData (seed : Bool) (s : CPU) :=
  if seed then s.mem.read64 (s.reg 29#5) else 0#64

def wordNext (seed : Bool) (s : CPU) :=
  let a := wordData seed s
  let t := if seed then s.put 28 a else s
  let t := t.write (s.mem.write64 (s.reg 30#5) a)
  let t := if seed then t.put 29 (s.reg 29#5+8) else t
  let t := (t.put 30 (s.reg 30#5+8)).put 7 (s.reg 7#5-1)
  t.advance (if s.reg 7#5 = 1#64 then wordWidth seed else 0)

def wordEvents (seed : Bool) (pc src dst : Addr) : Events :=
  if seed then
    [[.fetch pc 4,.read src .double],[.fetch (pc+4) 4,.write dst .double],
     [.fetch (pc+8) 2],[.fetch (pc+10) 2],[.fetch (pc+12) 2],[.fetch (pc+14) 4]]
  else
    [[.fetch pc 4,.write dst .double],[.fetch (pc+4) 2],[.fetch (pc+6) 2],[.fetch (pc+8) 4]]

theorem init_step (seed : Bool) (s : CPU) : execute (wordStart seed) s = wordInit seed s := by
  cases seed <;>
    simp (config := {decide := true}) [execute,wordStart,beginSeed,beginZero,mov,li,add,ins,lift,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,wordInit]
  all_goals simp [show s.reg 0#5 = 0#64 from rfl,CPU.advance,CPU.put,BitVec.add_assoc]

theorem init_events (seed : Bool) (s : CPU) :
    observations (wordStart seed) s = wordInitEvents seed s.pc := by
  cases seed <;>
    simp (config := {decide := true}) [observations,wordStart,beginSeed,beginZero,mov,li,add,ins,lift,
      wordInitEvents,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem word_step (seed : Bool) (s : CPU) : execute (wordCode seed) s = wordNext seed s := by
  have sub (v : Addr) : v + 18446744073709551615#64 = v - 1 := by bv_omega
  have last : s.reg 7#5 - 1#64 = 0#64 ↔ s.reg 7#5 = 1#64 := by bv_omega
  cases seed <;> by_cases h : s.reg 7#5 = 1#64
  all_goals simp (config := {decide := true}) [execute,wordCode,zeroWord,seedWord,ld,sd,add,br,
    ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,Width.load,Width.store,sub,wordNext,wordData,wordWidth,BitVec.add_assoc]
  all_goals simp [show s.reg 0#5 = 0#64 from rfl,CPU.advance,CPU.write,CPU.put,BitVec.add_assoc,last,h]

theorem word_events (seed : Bool) (s : CPU) :
    observations (wordCode seed) s = wordEvents seed s.pc (s.reg 29#5) (s.reg 30#5) := by
  cases seed <;>
    simp (config := {decide := true}) [observations,wordCode,zeroWord,seedWord,ld,sd,add,br,ins,lift,
      wordEvents,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms init_step
#print axioms init_events
#print axioms word_step
#print axioms word_events

end Crypto.BlsXmd.RISCV64
