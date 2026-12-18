import Proofs.BlsXmd.RISCVMix

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 125000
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

def incCode := [add 25 25 1 2]
def jumpCode := [ins (.jump (-190)) 2]
def incremented (s : CPU) := (s.put 25 (s.reg 25#5+1)).advance 2

theorem next_code : nextBlock = incCode ++ mixCode 4 ++ jumpCode := by rfl

theorem inc_step (s : CPU) : execute incCode s = incremented s := by
  simp (config := {decide := true}) [execute,incCode,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,incremented]
  rfl

theorem inc_events (s : CPU) : observations incCode s = [[.fetch s.pc 2]] := by rfl

def setPc (x : CPU) (pc : Addr) : CPU := {x with pc := pc}
theorem setPc_mem (x : CPU) (pc : Addr) : (setPc x pc).mem = x.mem := rfl
theorem setPc_reg (x : CPU) (pc : Addr) (r : Reg) : (setPc x pc).reg r = x.reg r := rfl
def jumped (x : CPU) : CPU := setPc x (x.pc + (-190#64))
theorem jump_mem (x : CPU) : (jumped x).mem = x.mem := setPc_mem x (x.pc + (-190#64))
theorem jump_reg (x : CPU) (r : Reg) : (jumped x).reg r = x.reg r := setPc_reg x (x.pc + (-190#64)) r
theorem jump_pc (t : CPU) : (jumped t).pc = t.pc + (-190#64) := rfl
theorem jump_step (t : CPU) : execute jumpCode t = jumped t := rfl
theorem jump_events (t : CPU) : observations jumpCode t = [[.fetch t.pc 2]] := rfl

def mixedState (s : CPU) : CPU := execute (mixCode 4) (incremented s)
def repeatState (s : CPU) : CPU := jumped (mixedState s)

def repeatEvents (s : CPU) :=
  [[.fetch s.pc 2]] ++ mixTrace (s.pc+2) (s.reg 20#5) (s.reg 24#5) 4 ++
    [[.fetch (s.pc+66) 2]]

theorem inc_reg (s : CPU) (r : Reg) (h : r ≠ 25#5) : (incremented s).reg r = s.reg r := by
  by_cases a : r = 0#5
  · subst r;rfl
  simp [incremented,a,h]

theorem incremented_rights (h : XorRights s) : XorRights (incremented s) := by
  constructor
  rw [inc_reg s 20#5 (by decide),inc_reg s 24#5 (by decide)]
  exact h.apart

theorem mixed_pc (h : XorRights s) : (mixedState s).pc = s.pc + 66#64 := by
  have q := (mix_run (incremented_rights h) 4 (by decide)).1.pc
  exact q.trans (by change s.pc + 2#64 + BitVec.ofNat 64 (16*4) = _;rw [BitVec.add_assoc];rfl)

theorem repeat_step (s : CPU) : execute nextBlock s = repeatState s := by
  rw [next_code,execute_append,execute_append,inc_step,jump_step]
  rfl

theorem repeat_events (h : XorRights s) : observations nextBlock s = repeatEvents s := by
  rw [next_code,observations_append,observations_append,inc_events,execute_append,inc_step,
    (mix_run (incremented_rights h) 4 (by decide)).2]
  have endStep : observations jumpCode (mixedState s) = [[.fetch (s.pc+66) 2]] := by
    rw [jump_events,mixed_pc h];rfl
  unfold mixedState at endStep
  rw [endStep,inc_reg s 20#5 (by decide),inc_reg s 24#5 (by decide)]
  rfl

theorem repeat_data (rights : XorRights s) (seed suffix : ByteArray) (i : Nat)
    (size : seed.size = 32) (first : Holds s.mem (s.reg 20#5) seed)
    (digest : Holds s.mem (s.reg 20#5+32#64)
      (EthLib.Cryptography.Hash.Sha256.hash (preimage seed suffix i)))
    (index : s.reg 25#5 = BitVec.ofNat 64 (i+1)) :
    Holds (repeatState s).mem (s.reg 24#5) (previous seed suffix (i+1)) ∧
    (repeatState s).reg 25#5 = BitVec.ofNat 64 (i+1+1) := by
  have rights' := incremented_rights rights
  simp only [repeatState,jump_mem,jump_reg,mixedState]
  have a := inc_reg s 20#5 (by decide)
  have b := inc_reg s 24#5 (by decide)
  rw [← a] at first digest
  rw [← b]
  refine ⟨mix_bytes rights' seed suffix i size first digest,?_⟩
  have same := (mix_run rights' 4 (by decide)).1.other 25#5 (by decide) (by decide)
  simp only [same]
  have main : (incremented s).reg 25#5 = s.reg 25#5 + 1#64 := by simp (config := {decide := true}) [incremented]
  rw [main]
  rw [index,BitVec.ofNat_add (i+1) 1]

#print axioms next_code
#print axioms inc_step
#print axioms inc_events
#print axioms setPc_mem
#print axioms setPc_reg
#print axioms jump_mem
#print axioms jump_reg
#print axioms jump_pc
#print axioms jump_step
#print axioms jump_events
#print axioms inc_reg
#print axioms incremented_rights
#print axioms mixed_pc
#print axioms repeat_step
#print axioms repeat_events
#print axioms repeat_data

end Crypto.BlsXmd.RISCV64
