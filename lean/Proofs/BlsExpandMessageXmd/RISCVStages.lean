import Proofs.BlsExpandMessageXmd.RISCVEffects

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


structure Readable (s : CPU) : Prop where
  at10 : (Access.read (s.reg 10#5+16#64) .double).permitted s.mem = true
  at11 : (Access.read (s.reg 11#5+16#64) .double).permitted s.mem = true
  at12 : (Access.read (s.reg 12#5) .double).permitted s.mem = true
  at13 : (Access.read (s.reg 13#5) .double).permitted s.mem = true
  at14 : (Access.read (s.reg 14#5) .double).permitted s.mem = true

def lengthTrace (base : Addr) (s : CPU) : Events :=
  [[.fetch (addr base 28) 4,.read (s.reg 12#5) .double], [.fetch ((addr base 28)+4) 2], [.fetch ((addr base 28)+6) 2], [.fetch ((addr base 28)+8) 4]]

theorem length_run (h : Readable s) (k : Kept s t) (pc : t.pc = addr (target c) 28)
    (loaded : Ready c t) :
    Local c t (lengthTrace (target c) s) (lengthState t) ∧ Kept s (lengthState t) ∧
      (lengthState t).pc = addr (target c) (if maxLength < (len s).toNat then 116 else 40) ∧
      (lengthState t).reg 22#5 = len s := by
  have obs := length_events t
  rw [lengthLog,pc,k.reg 12#5 (by decide) (by decide) (by decide)] at obs
  have permit : Permitted t (lengthTrace (target c) s) := by
    intro e hit
    change e ∈ [Access.read (s.reg 12#5) .double] at hit
    rw [k.mem]
    rw [List.mem_singleton] at hit;subst e;exact h.at12
  have run := fragment fragments.2.1 pc loaded (length_step t) obs permit
  refine ⟨run,k.trans (length_kept t),?_,?_⟩
  · simp only [lengthState,setPc,pc,addr,BitVec.add_assoc,len,k.mem,k.reg 12#5 (by decide) (by decide) (by decide)]
    split <;> rfl
  · simp (config := {decide := true}) [lengthState,setPc_reg,len,k.mem,k.reg 12#5 (by decide) (by decide) (by decide)]

def countsTrace (base : Addr) (s : CPU) : Events :=
  [[.fetch (addr base 40) 4,.read (s.reg 10#5+16#64) .double], [.fetch ((addr base 40)+4) 4,.read (s.reg 11#5+16#64) .double], [.fetch ((addr base 40)+8) 2], [.fetch ((addr base 40)+10) 4]]

theorem counts_run (h : Readable s) (k : Kept s t) (pc : t.pc = addr (target c) 40)
    (loaded : Ready c t) (n : t.reg 22#5 = len s) :
    Local c t (countsTrace (target c) s) (countsState t) ∧ Kept s (countsState t) ∧
      (countsState t).pc = addr (target c) (if (msg s+dst s).toNat < (dst s).toNat then 148 else 54) ∧
      (countsState t).reg 22#5 = len s ∧ (countsState t).reg 5#5 = (msg s+dst s) := by
  have obs := counts_events t
  rw [countsLog,pc,k.reg 10#5 (by decide) (by decide) (by decide),k.reg 11#5 (by decide) (by decide) (by decide)] at obs
  have permit : Permitted t (countsTrace (target c) s) := by
    intro e hit
    change e ∈ [Access.read (s.reg 10#5+16#64) .double,Access.read (s.reg 11#5+16#64) .double] at hit
    rw [k.mem]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact h.at10
    · exact h.at11
  have run := fragment fragments.2.2.1 pc loaded (counts_step t) obs permit
  refine ⟨run,k.trans (counts_kept t),?_,?_,?_⟩
  · simp only [countsState,setPc,pc,addr,BitVec.add_assoc,msg,dst,k.mem,k.reg 10#5 (by decide) (by decide) (by decide),k.reg 11#5 (by decide) (by decide) (by decide)]
    split <;> rfl
  · simp (config := {decide := true}) [countsState,setPc_reg,n]
  · simp (config := {decide := true}) [countsState,setPc_reg,msg,dst,k.mem,k.reg 10#5 (by decide) (by decide) (by decide),k.reg 11#5 (by decide) (by decide) (by decide)]

def fixedTrace (base : Addr) (_s : CPU) : Events :=
  [[.fetch (addr base 54) 2], [.fetch ((addr base 54)+2) 2], [.fetch ((addr base 54)+4) 4]]

theorem fixed_run (_h : Readable s) (k : Kept s t) (pc : t.pc = addr (target c) 54)
    (loaded : Ready c t) (n : t.reg 22#5 = len s)
    (x : t.reg 5#5 = (msg s+dst s)) :
    Local c t (fixedTrace (target c) s) (fixedState t) ∧ Kept s (fixedState t) ∧
      (fixedState t).pc = addr (target c) (if (msg s+dst s+4096).toNat < 4096 then 148 else 62) ∧
      (fixedState t).reg 22#5 = len s ∧ (fixedState t).reg 5#5 = (msg s+dst s+4096) := by
  have obs := fixed_events t
  rw [fixedLog,pc] at obs
  have permit : Permitted t (fixedTrace (target c) s) := by
    intro e hit
    change e ∈ ([] : List Access) at hit;contradiction
  have run := fragment fragments.2.2.2.1 pc loaded (fixed_step t) obs permit
  refine ⟨run,k.trans (fixed_kept t),?_,?_,?_⟩
  · simp only [fixedState,setPc,pc,addr,BitVec.add_assoc,x]
    split <;> rfl
  · simp (config := {decide := true}) [fixedState,setPc_reg,n]
  · simp (config := {decide := true}) [fixedState,setPc_reg,x]

def scratchTrace (base : Addr) (s : CPU) : Events :=
  [[.fetch (addr base 62) 4,.read (s.reg 13#5) .double], [.fetch ((addr base 62)+4) 4]]

theorem scratch_run (h : Readable s) (k : Kept s t) (pc : t.pc = addr (target c) 62)
    (loaded : Ready c t) (n : t.reg 22#5 = len s)
    (x : t.reg 5#5 = (msg s+dst s+4096)) :
    Local c t (scratchTrace (target c) s) (scratchState t) ∧ Kept s (scratchState t) ∧
      (scratchState t).pc = addr (target c) (if (work s).toNat < (msg s+dst s+4096).toNat then 148 else 70) ∧
      (scratchState t).reg 22#5 = len s := by
  have obs := scratch_events t
  rw [scratchLog,pc,k.reg 13#5 (by decide) (by decide) (by decide)] at obs
  have permit : Permitted t (scratchTrace (target c) s) := by
    intro e hit
    change e ∈ [Access.read (s.reg 13#5) .double] at hit
    rw [k.mem]
    rw [List.mem_singleton] at hit;subst e;exact h.at13
  have run := fragment fragments.2.2.2.2.1 pc loaded (scratch_step t) obs permit
  refine ⟨run,k.trans (scratch_kept t),?_,?_⟩
  · simp only [scratchState,setPc,pc,addr,BitVec.add_assoc,work,k.mem,k.reg 13#5 (by decide) (by decide) (by decide),x]
    split <;> rfl
  · simp (config := {decide := true}) [scratchState,setPc_reg,n]

def outputTrace (base : Addr) (s : CPU) : Events :=
  [[.fetch (addr base 70) 4], [.fetch ((addr base 70)+4) 4,.read (s.reg 14#5) .double], [.fetch ((addr base 70)+8) 4]]

theorem output_run (h : Readable s) (k : Kept s t) (pc : t.pc = addr (target c) 70)
    (loaded : Ready c t) (n : t.reg 22#5 = len s) :
    Local c t (outputTrace (target c) s) (outputState t) ∧ Kept s (outputState t) ∧
      (outputState t).pc = addr (target c) (if (outSize s).toNat < (len s+24).toNat then 148 else 82) := by
  have obs := output_events t
  rw [outputLog,pc,k.reg 14#5 (by decide) (by decide) (by decide)] at obs
  have permit : Permitted t (outputTrace (target c) s) := by
    intro e hit
    change e ∈ [Access.read (s.reg 14#5) .double] at hit
    rw [k.mem]
    rw [List.mem_singleton] at hit;subst e;exact h.at14
  have run := fragment fragments.2.2.2.2.2.1 pc loaded (output_step t) obs permit
  refine ⟨run,k.trans (output_kept t),?_⟩
  · simp only [outputState,setPc,pc,addr,BitVec.add_assoc,outSize,k.mem,k.reg 14#5 (by decide) (by decide) (by decide),n]
    split <;> rfl

#print axioms length_run
#print axioms counts_run
#print axioms fixed_run
#print axioms scratch_run
#print axioms output_run

end Crypto.BlsExpandMessageXmd.RISCV64
