import Proofs.BlsXmd.RISCVEqual
import Proofs.BlsXmd.Capacity

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsExpandMessageXmd.RISCV64

open Crypto.BlsXmd
open Crypto.BlsXmd.RISCV64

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



variable {c : Context} {s t u : CPU} {i j n : Nat}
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



open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot HmacRoutine
  enteredFrame_memory enteredFrame_reg enteredFrame_pc enteredFrame_sp restoredFrame_memory
  returned_other_register epilogue_restores prologueEvents epilogueEvents spillEvents
  runOps runOpsEvents enter_events return_events enter_frame return_frame runRange
  entered_decoded returned_decoded)

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
variable {base : Addr}

abbrev Run := Crypto.BlsXmd.RISCV64.Path
abbrev Route := Crypto.BlsXmd.Path

def target (c : Context) := Part.wrapper.address c.base
abbrev Local (c : Context) := Crypto.BlsXmd.RISCV64.Local outerInstructions (target c)
abbrev Ready (c : Context) := Crypto.BlsXmd.RISCV64.Ready outerInstructions (target c)

def len (s : CPU) := s.mem.read64 (s.reg 12#5)
def msg (s : CPU) := s.mem.read64 (s.reg 10#5 + 16#64)
def dst (s : CPU) := s.mem.read64 (s.reg 11#5 + 16#64)
def work (s : CPU) := s.mem.read64 (s.reg 13#5)
def outSize (s : CPU) := s.mem.read64 (s.reg 14#5)


def route (s : CPU) := path (msg s) (dst s) (len s) (work s) (outSize s)

theorem route_code (s : CPU) :
    (route s).code = status (msg s).toNat (dst s).toNat (len s).toNat (work s).toNat (outSize s).toNat :=
  path_status _ _ _ _ _

theorem route_success (s : CPU) : route s = .expand ↔
    (len s).toNat ≤ maxLength ∧ required (msg s).toNat (dst s).toNat ≤ (work s).toNat ∧
    24 + (len s).toNat ≤ (outSize s).toNat := admitted _ _ _ _ _

def lengthGate := [ld 22 12 0,li 5 8192,add 5 5 (-32) 2,br .ltu 5 22 80]
def lengthState (s : CPU) := setPc (((s.put 22 (len s)).put 5 8192).put 5 8160)
  (s.pc + if maxLength < (len s).toNat then 88#64 else 12#64)
def lengthLog (s : CPU) : Events := [[.fetch s.pc 4,.read (s.reg 12#5) .double], [.fetch (s.pc+4) 2], [.fetch (s.pc+6) 2], [.fetch (s.pc+8) 4]]

def countsGate := [ld 5 10 16,ld 6 11 16,ins (.add 5 5 6) 2,br .ltu 5 6 98]
def countsState (s : CPU) := setPc (((s.put 5 (msg s)).put 6 (dst s)).put 5 (msg s+dst s))
  (s.pc + if (msg s+dst s).toNat < (dst s).toNat then 108#64 else 14#64)
def countsLog (s : CPU) : Events := [[.fetch s.pc 4,.read (s.reg 10#5+16#64) .double], [.fetch (s.pc+4) 4,.read (s.reg 11#5+16#64) .double], [.fetch (s.pc+8) 2], [.fetch (s.pc+10) 4]]

def fixedGate := [li 6 4096,ins (.add 5 5 6) 2,br .ltu 5 6 90]
def fixedState (s : CPU) := setPc ((s.put 6 4096).put 5 (s.reg 5#5+4096))
  (s.pc + if (s.reg 5#5+4096).toNat < 4096 then 94#64 else 8#64)
def fixedLog (s : CPU) : Events := [[.fetch s.pc 2], [.fetch (s.pc+2) 2], [.fetch (s.pc+4) 4]]

def scratchGate := [ld 6 13 0,br .ltu 6 5 82]
def scratchState (s : CPU) := setPc (s.put 6 (work s))
  (s.pc + if (work s).toNat < (s.reg 5#5).toNat then 86#64 else 8#64)
def scratchLog (s : CPU) : Events := [[.fetch s.pc 4,.read (s.reg 13#5) .double], [.fetch (s.pc+4) 4]]

def outputGate := [add 5 22 24,ld 6 14 0,br .ltu 6 5 70]
def outputState (s : CPU) := setPc ((s.put 5 (s.reg 22#5+24)).put 6 (outSize s))
  (s.pc + if (outSize s).toNat < (s.reg 22#5+24).toNat then 78#64 else 12#64)
def outputLog (s : CPU) : Events := [[.fetch s.pc 4], [.fetch (s.pc+4) 4,.read (s.reg 14#5) .double], [.fetch (s.pc+8) 4]]

def jump := [lift (.jal 1 (-3986))]
def report (tooLong : Bool) := [li 10 (if tooLong then 11 else 1)]

theorem fragments :
    checkFragment outerInstructions 0 save = true ∧
    checkFragment outerInstructions 28 lengthGate = true ∧
    checkFragment outerInstructions 40 countsGate = true ∧
    checkFragment outerInstructions 54 fixedGate = true ∧
    checkFragment outerInstructions 62 scratchGate = true ∧
    checkFragment outerInstructions 70 outputGate = true ∧
    checkFragment outerInstructions 82 jump = true ∧
    checkFragment outerInstructions 86 restore = true ∧
    checkFragment outerInstructions 116 (report true) = true ∧
    checkFragment outerInstructions 118 restore = true ∧
    checkFragment outerInstructions 148 (report false) = true ∧
    checkFragment outerInstructions 150 restore = true := by decide +kernel

#print axioms route_code
#print axioms route_success
#print axioms fragments

end Crypto.BlsExpandMessageXmd.RISCV64
