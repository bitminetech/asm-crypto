import Proofs.BlsXmd.RISCVArgumentRun
import Proofs.HMACSHA256.RISCV64FrameTrace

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

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot HmacRoutine
  enteredFrame_memory enteredFrame_reg enteredFrame_pc enteredFrame_sp restoredFrame_memory
  returned_other_register epilogue_restores prologueEvents epilogueEvents spillEvents
  runOps runOpsEvents enter_events return_events enter_frame return_frame runRange
  entered_decoded returned_decoded)

theorem lift_execute (ops : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    execute (ops.map lift) s = runOps ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.map_cons,execute,runOps,List.foldl_cons]
    exact ih _

theorem lift_events (ops : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    observations (ops.map lift) s = runOpsEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.map_cons,observations,runOpsEvents,ih]
    rfl

theorem save_step (s : CPU) : execute save s = enteredFrame .key s := by
  have h := enter_frame .key s
  rw [runRange,entered_decoded,Option.map_some] at h
  rw [save,lift_execute];exact Option.some.inj h

theorem restore_step (s : CPU) : execute restore s = restoredFrame .key s := by
  have h := return_frame .key s
  rw [runRange,returned_decoded,Option.map_some] at h
  rw [restore,lift_execute];exact Option.some.inj h

theorem save_events (s : CPU) : observations save s = prologueEvents .key s.pc (s.reg 2#5) := by
  rw [save,lift_events,enter_events]

theorem restore_events (s : CPU) : observations restore s = epilogueEvents .key s.pc (s.reg 2#5) := by
  rw [restore,lift_events,return_events]

def SaveHeld (p : Plan c) := ∀ q, p.save.Contains q → c.sc.exclusive q

theorem spill_ready (h : Rights c.sc s.mem) (held : SaveHeld p) (saving : Bool)
    (pc : Addr) (slots : List FrameSlot) (valid : ∀ x ∈ slots, x.index < 13) :
    Permitted s (spillEvents .key saving p.sp pc slots) := by
  induction slots generalizing pc with
  | nil => intro e hit;change e ∈ ([] : List Access) at hit;contradiction
  | cons slot tail ih =>
    have bound := valid slot (by simp)
    have fit : 0+8*slot.index+8 ≤ p.save.bytes := by change _ ≤ 112;omega
    have align := addr_aligned p.sp (0+8*slot.index) (by have := p.window.stack;omega) (by omega)
    intro e hit
    rw [spillEvents,accesses,List.flatMap_cons,List.mem_append] at hit
    rcases hit with first | rest
    · simp only [List.drop_succ_cons,List.drop_zero,List.mem_singleton] at first
      subst e
      cases saving
      · simp only [Bool.false_eq_true,if_false,Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
        exact ⟨align,h.load p.saves (fun q g => .inr (held q g)) _ 8 fit⟩
      · simp only [if_true,Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
        exact ⟨align,h.store p.saves held _ 8 fit⟩
    · exact ih _ (fun x hx => valid x (by simp [hx])) e rest

theorem save_permit (h : Rights c.sc s.mem) (held : SaveHeld p)
    (sp : s.reg 2#5 - 112#64 = p.sp) :
    Permitted s (prologueEvents .key s.pc (s.reg 2#5)) := by
  have eq : s.reg 2#5 - BitVec.ofNat 64 HmacRoutine.key.frameSize = p.sp := sp
  rw [prologueEvents,eq]
  exact spill_ready h held true _ _ (by decide +kernel)

theorem restore_permit (h : Rights c.sc s.mem) (held : SaveHeld p) (sp : s.reg 2#5 = p.sp) :
    Permitted s (epilogueEvents .key s.pc (s.reg 2#5)) := by
  rw [epilogueEvents,sp]
  apply Permitted.append
  · exact spill_ready h held false _ _ (by decide +kernel)
  · intro e hit;change e ∈ ([] : List Access) at hit;contradiction

#print axioms lift_execute
#print axioms lift_events
#print axioms save_step
#print axioms restore_step
#print axioms save_events
#print axioms restore_events
#print axioms spill_ready
#print axioms save_permit
#print axioms restore_permit

end Crypto.BlsXmd.RISCV64
