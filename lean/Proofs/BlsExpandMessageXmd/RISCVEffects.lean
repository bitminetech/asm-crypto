import Proofs.BlsExpandMessageXmd.RISCVGate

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


structure Kept (s t : CPU) : Prop where
  mem : t.mem = s.mem
  reg : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 22#5 → t.reg r = s.reg r

theorem Kept.trans (h : Kept s t) (k : Kept t u) : Kept s u :=
  ⟨k.mem.trans h.mem,fun r a b d => (k.reg r a b d).trans (h.reg r a b d)⟩

theorem length_step (s : CPU) : execute lengthGate s = lengthState s := by
  simp (config := {decide := true}) [execute,lengthGate,lengthState,len,ld,li,add,maxLength,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Branch.taken,BitVec.ult,Width.load]
  all_goals split <;> simp [CPU.advance,CPU.put,setPc,BitVec.add_assoc]

theorem length_events (s : CPU) : observations lengthGate s = lengthLog s := by
  simp (config := {decide := true}) [observations,lengthGate,lengthLog,ld,li,add,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem length_kept (s : CPU) : Kept s (lengthState s) := by
  refine ⟨rfl,?_⟩
  intro r a b d
  by_cases z : r = 0#5
  · subst r;rfl
  simp [lengthState,setPc_reg,z,a,d]

theorem counts_step (s : CPU) : execute countsGate s = countsState s := by
  simp (config := {decide := true}) [execute,countsGate,countsState,msg,dst,ld,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Branch.taken,BitVec.ult,Width.load]
  all_goals split <;> simp [CPU.advance,CPU.put,setPc,BitVec.add_assoc]

theorem counts_events (s : CPU) : observations countsGate s = countsLog s := by
  simp (config := {decide := true}) [observations,countsGate,countsLog,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem counts_kept (s : CPU) : Kept s (countsState s) := by
  refine ⟨rfl,?_⟩
  intro r a b d
  by_cases z : r = 0#5
  · subst r;rfl
  simp [countsState,setPc_reg,z,a,b]

theorem fixed_step (s : CPU) : execute fixedGate s = fixedState s := by
  simp (config := {decide := true}) [execute,fixedGate,fixedState,li,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Branch.taken,BitVec.ult,Width.load,show s.reg 0#5 = 0#64 from rfl]
  all_goals split <;> simp [CPU.advance,CPU.put,setPc,BitVec.add_assoc]

theorem fixed_events (s : CPU) : observations fixedGate s = fixedLog s := by
  simp (config := {decide := true}) [observations,fixedGate,fixedLog,li,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem fixed_kept (s : CPU) : Kept s (fixedState s) := by
  refine ⟨rfl,?_⟩
  intro r a b d
  by_cases z : r = 0#5
  · subst r;rfl
  simp [fixedState,setPc_reg,z,a,b]

theorem scratch_step (s : CPU) : execute scratchGate s = scratchState s := by
  simp (config := {decide := true}) [execute,scratchGate,scratchState,work,ld,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Branch.taken,BitVec.ult,Width.load]
  all_goals split <;> simp [CPU.advance,CPU.put,setPc,BitVec.add_assoc]

theorem scratch_events (s : CPU) : observations scratchGate s = scratchLog s := by
  simp (config := {decide := true}) [observations,scratchGate,scratchLog,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step]

theorem scratch_kept (s : CPU) : Kept s (scratchState s) := by
  refine ⟨rfl,?_⟩
  intro r a b d
  by_cases z : r = 0#5
  · subst r;rfl
  simp [scratchState,setPc_reg,z,b]

theorem output_step (s : CPU) : execute outputGate s = outputState s := by
  simp (config := {decide := true}) [execute,outputGate,outputState,add,ld,outSize,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Branch.taken,BitVec.ult,Width.load]
  all_goals split <;> simp [CPU.advance,CPU.put,setPc,BitVec.add_assoc]

theorem output_events (s : CPU) : observations outputGate s = outputLog s := by
  simp (config := {decide := true}) [observations,outputGate,outputLog,add,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem output_kept (s : CPU) : Kept s (outputState s) := by
  refine ⟨rfl,?_⟩
  intro r a b d
  by_cases z : r = 0#5
  · subst r;rfl
  simp [outputState,setPc_reg,z,a,b]

#print axioms Kept.trans
#print axioms length_step
#print axioms length_events
#print axioms length_kept
#print axioms counts_step
#print axioms counts_events
#print axioms counts_kept
#print axioms fixed_step
#print axioms fixed_events
#print axioms fixed_kept
#print axioms scratch_step
#print axioms scratch_events
#print axioms scratch_kept
#print axioms output_step
#print axioms output_events
#print axioms output_kept

end Crypto.BlsExpandMessageXmd.RISCV64
