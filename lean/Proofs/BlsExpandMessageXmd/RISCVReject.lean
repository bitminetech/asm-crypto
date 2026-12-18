import Proofs.BlsExpandMessageXmd.RISCVPost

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


variable {v w : CPU} {d : Context}

def failLog (c : Context) (s : CPU) :=
  let off := destination (route s)
  [[Access.fetch (addr (target c) off) 2]] ++ leaveLog c s (off+2)

theorem report_step (b : Bool) (t : CPU) :
    execute (report b) t = (t.put 10 (if b then 11 else 1)).advance 2 := by
  cases b <;> simp (config := {decide := true}) [execute,report,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step]
  all_goals simp [CPU.advance,CPU.put,show t.reg 0#5 = 0#64 from rfl]

theorem reject_at (k : Route) (no : k ≠ .expand) :
    ∃ b, checkFragment outerInstructions (destination k) (report b) = true ∧
      checkFragment outerInstructions (destination k+2) restore = true ∧
      (if b then 11 else 1 : Addr) = k.code := by
  have checks := fragments.2.2.2.2.2.2.2.2
  cases k with
  | expand => contradiction
  | length => exact ⟨true,checks.1,checks.2.1,rfl⟩
  | _ => exact ⟨false,checks.2.2.1,checks.2.2.2,rfl⟩

theorem Request.fail_run (r : Request c s) (no : route s ≠ .expand)
    (k : Kept (start s) t) (pc : t.pc = addr (target c) (destination (route s)))
    (loaded : Ready c t) :
    ∃ out, Local c t (failLog c s) out ∧ Post r out := by
  obtain ⟨b,check,ret,code⟩ := reject_at _ no
  have step := report_step b t
  rw [code] at step
  have obs : observations (report b) t = [[Access.fetch (addr (target c) (destination (route s))) 2]] := by
    rw [← pc];rfl
  have run := fragment check pc loaded step obs
    (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction)
  have next : (reported s t).pc = addr (target c) (destination (route s)+2) := by
    change t.pc+2#64 = _
    rw [pc,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]
  have ready := r.reject no k
  have exit := ready.leave (loaded.keep run) _ ret next
  exact ⟨_,run.append exit,ready.post⟩

#print axioms report_step
#print axioms reject_at
#print axioms Request.fail_run

end Crypto.BlsExpandMessageXmd.RISCV64
