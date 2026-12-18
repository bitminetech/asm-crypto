import Proofs.BlsExpandMessageXmd.RISCVBind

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
def Request.output (r : Request c s) :=
  outputList r.uniform.extent r.message.value.bytes r.tag.value.bytes (len s).toNat

structure Post (r : Request c s) (t : CPU) : Prop where
  status : t.reg 10#5 = (route s).code
  returned : t.pc = s.reg 1#5
  abi : ABI s t
  good : route s = .expand → EncodedByteList t.mem r.uniform.region.base r.output
  failed : route s ≠ .expand → Same s.mem t.mem r.uniform.region ∧ Same s.mem t.mem r.scratch.region


structure Leaving (r : Request c s) (t : CPU) : Prop where
  plain : Plain s t
  sp : t.reg 2#5 = (slots s).base
  saved : Same (start s).mem t.mem (slots s)
  rights : Rights c.sc t.mem
  status : t.reg 10#5 = (route s).code
  good : route s = .expand → EncodedByteList t.mem r.uniform.region.base r.output
  failed : route s ≠ .expand → Same s.mem t.mem r.uniform.region ∧ Same s.mem t.mem r.scratch.region

variable {r : Request c s}

theorem Leaving.post (h : Leaving r t) : Post r (restoredFrame .key t) := by
  have sp : t.reg 2#5 = (enteredFrame .key s).reg 2#5 := h.sp.trans (enteredFrame_sp .key s).symm
  obtain ⟨stack,pc,regs⟩ := epilogue_restores .key s t sp r.link (by
    intro i
    dsimp only
    rw [h.sp]
    exact h.saved _ (caller_region_contains_offset _ r.slotsValid (0+ i.val)
      (by change 0+ i.val < 112;omega)))
  refine ⟨(restored_other _ _ (by decide)).trans h.status,pc,
    ⟨⟨(restored_other _ _ (by decide)).trans h.plain.gp,
       (restored_other _ _ (by decide)).trans h.plain.tp⟩,stack,regs⟩,?_,?_⟩
  · rw [restoredFrame_memory];exact h.good
  · rw [restoredFrame_memory];exact h.failed

def leaveLog (c : Context) (s : CPU) (off : Nat) :=
  epilogueEvents .key (addr (target c) off) (slots s).base

theorem Leaving.leave (h : Leaving r t) (loaded : Ready c t) (off : Nat)
    (check : checkFragment outerInstructions off restore = true) (pc : t.pc = addr (target c) off) :
    Local c t (leaveLog c s off) (restoredFrame .key t) := by
  have obs := restore_events t
  rw [pc,h.sp] at obs
  apply fragment check pc loaded (restore_step t) obs
  apply Permitted.append
  · exact r.spill h.rights false _ _ (by decide +kernel)
  · intro e hit;change e ∈ ([] : List Access) at hit;contradiction

theorem Request.accept (r : Request c s) (ok : route s = .expand) (st : Sent c s t)
    (post : WorkerPost (r.plan ok) t u) : Leaving r u := by
  have same := post.unchanged (slots s) r.ownInner r.ownStack r.ownWork r.ownOutput
  rw [st.mem] at same
  refine ⟨st.plain.trans post.abi.toPlain,post.abi.stack.trans st.sp,same,post.rights,?_,
    fun _ => post.output,fun no => False.elim (no ok)⟩
  rw [ok];exact post.success

def reported (s t : CPU) := (t.put 10 (route s).code).advance 2

theorem Request.reject (r : Request c s) (no : route s ≠ .expand) (k : Kept (start s) t) :
    Leaving r (reported s t) := by
  have keep (j : Reg) (a : j ≠ 5#5) (b : j ≠ 6#5) (d : j ≠ 22#5) (e : j ≠ 10#5) :
      (reported s t).reg j = (start s).reg j := by
    apply Eq.trans _ (k.reg j a b d)
    by_cases z : j = 0#5
    · subst j;rfl
    simp [reported,e,z]
  have mem : (reported s t).mem = (start s).mem := k.mem
  refine ⟨?_,(keep _ (by decide) (by decide) (by decide) (by decide)).trans
    (enteredFrame_sp .key s),?_,?_,?_,fun ok => False.elim (no ok),?_⟩
  · constructor <;> exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans
      (enteredFrame_reg .key s _ (by decide))
  · rw [mem];exact Same.refl _ _
  · rw [mem];exact r.rights.keep (save_writes s)
  · simp (config := {decide := true}) [reported]
  · rw [mem]
    exact fun _ => ⟨r.saved (fun q hit => r.ownOutput q hit.symm),r.saved (fun q hit => r.ownWork q hit.symm)⟩

#print axioms Leaving.post
#print axioms Leaving.leave
#print axioms Request.accept
#print axioms Request.reject

end Crypto.BlsExpandMessageXmd.RISCV64
