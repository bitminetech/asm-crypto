import Proofs.BlsXmd.RISCVEnter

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

def exitEvents (c : Context) (sp : Addr) : Events :=
  [[.fetch (addr c.base 572) 2]] ++ epilogueEvents .key (addr c.base 574) sp

def zeroStatus (s : CPU) := (s.put 10 0).advance 2

theorem zero_step (s : CPU) : execute [li 10 0] s = zeroStatus s := by
  simp (config := {decide := true}) [execute,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,zeroStatus]
  all_goals rfl

theorem zero_sp (s : CPU) : (zeroStatus s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [zeroStatus]

theorem Complete.leave (h : Complete p t) (held : SaveHeld p) (loaded : c.Ready t) :
    c.Local t (exitEvents c p.sp) (restoredFrame .key (zeroStatus t)) := by
  have obs : observations [li 10 0] t = [[.fetch (addr c.base 572) 2]] := by rw [← h.pc];rfl
  have step := fragment (loop_exact c.image).2.1 h.pc loaded (zero_step t) obs
    (by intro e hit;change e ∈ ([] : List Access) at hit;contradiction)
  have pc : (zeroStatus t).pc = addr c.base 574 := by
    change t.pc+2#64 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  have stack := (zero_sp t).trans h.stable.stack
  have rights : Rights c.sc (zeroStatus t).mem := h.stable.rights
  have events := restore_events (zeroStatus t)
  have permit := restore_permit rights held stack
  rw [pc,stack] at events permit
  exact step.append (fragment (loop_exact c.image).2.2 pc (loaded.keep step) (restore_step _) events permit)

structure ABI (s t : CPU) : Prop extends Plain s t where
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem restored_other (t : CPU) (r : Reg) (kind : r = 3#5 ∨ r = 4#5 ∨ r = 10#5) :
    (restoredFrame .key t).reg r = t.reg r := by
  rcases kind with rfl | rfl | rfl
  all_goals exact returned_other_register _ _ _ (by decide) (by decide +kernel)

theorem Enter.restored (r : Enter p msg dst s) (f : Frame p (start s) t) (g : Stable p t) :
    let out := restoredFrame .key (zeroStatus t)
    ABI s out ∧ out.pc = s.reg 1#5 ∧ out.reg 10#5 = 0#64 := by
  have same := f.away p.save p.saveStack p.saveWork p.saveOutput
  have stack := (zero_sp t).trans g.stack
  have sp : (zeroStatus t).reg 2#5 = (enteredFrame .key s).reg 2#5 :=
    stack.trans ((enteredFrame_sp .key s).trans r.stack).symm
  obtain ⟨top,link,regs⟩ := epilogue_restores .key s (zeroStatus t) sp r.link (by
    intro i
    dsimp only
    rw [stack]
    exact same _ (caller_region_contains_offset p.save p.saves (0+ i.val)
      (by change 0+ i.val < 112;omega)))
  refine ⟨⟨⟨?_,?_⟩,top,regs⟩,link,?_⟩
  · rw [restored_other _ _ (by decide)]
    have gp : (zeroStatus t).reg 3#5 = t.reg 3#5 := by simp (config := {decide := true}) [zeroStatus]
    exact gp.trans (f.gp.trans (enteredFrame_reg _ _ _ (by decide)))
  · rw [restored_other _ _ (by decide)]
    have tp : (zeroStatus t).reg 4#5 = t.reg 4#5 := by simp (config := {decide := true}) [zeroStatus]
    exact tp.trans (f.tp.trans (enteredFrame_reg _ _ _ (by decide)))
  · rw [restored_other _ _ (by decide)]
    simp (config := {decide := true}) [zeroStatus]

#print axioms zero_step
#print axioms zero_sp
#print axioms Complete.leave
#print axioms restored_other
#print axioms Enter.restored

end Crypto.BlsXmd.RISCV64
