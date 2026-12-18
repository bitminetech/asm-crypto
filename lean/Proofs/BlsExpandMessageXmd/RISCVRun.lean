import Proofs.BlsExpandMessageXmd.RISCVReject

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

structure Loaded (c : Context) (s : CPU) : Prop where
  ready : ReadyCode c s
  wrapper : Placed c .wrapper s

inductive Trace (r : Request c s) : Events → Prop where
  | failure (no : route s ≠ .expand) : Trace r (headLog c s ++ failLog c s)
  | success (ok : route s = .expand) {entry : CPU} (sent : Sent c s entry)
      (loaded : c.Ready entry) {body : Events}
      (trace : WorkerTrace (r.plan ok) (r.input ok r.message) (r.input ok r.tag) entry body) :
      Trace r (((headLog c s ++ jumpLog c) ++ body) ++ leaveLog c s 86)

noncomputable def Request.bound (r : Request c s) :=
  if ok : route s = .expand then 46+(r.plan ok).workerCost else 46

theorem Trace.bound {r : Request c s} (tr : Trace r events) : events.length ≤ r.bound := by
  have h : (headLog c s).length ≤ 30 := by
    rw [headLog,List.length_append]
    change 14+_ ≤ 30
    have := gate_length (target c) s (route s)
    omega
  cases tr with
  | failure no =>
    rw [Request.bound,dif_neg no,List.length_append]
    change (headLog c s).length+16 ≤ 46
    omega
  | @success ok _ _ _ body worker =>
    rw [Request.bound,dif_pos ok,List.length_append,List.length_append,List.length_append]
    change (headLog c s).length+1+body.length+15 ≤ _
    have := worker.bound
    omega

theorem Request.run (r : Request c (c.cpu s)) (loaded : Loaded c s) :
    ∃ out log, Run c s log out ∧ Post r (c.cpu out) ∧ Trace r log := by
  have ready : Ready c (c.cpu s) := loaded.wrapper.ready
  obtain ⟨t,head,k,pc⟩ := r.head ready
  by_cases ok : route (c.cpu s) = .expand
  · rw [ok] at pc
    obtain ⟨jump,sent⟩ := k.sent (c := c) pc (ready.keep head)
    obtain ⟨entry,first,eq⟩ := loaded.wrapper.realize (head.append jump)
    rw [eq] at sent
    have code := loaded.ready.keep first
    obtain ⟨last,body,middle,post,trace⟩ := (r.worker ok sent).worker code
    have path := first.append middle
    have leaving := r.accept ok sent post
    have ret := leaving.leave (loaded.wrapper.keep path).ready 86 fragments.2.2.2.2.2.2.2.1
      (post.returned.trans sent.ra)
    obtain ⟨out,tail,eq'⟩ := (loaded.wrapper.keep path).realize ret
    refine ⟨out,_,path.append tail,?_,.success ok sent code.worker_view trace⟩
    rw [← eq'];exact leaving.post
  · obtain ⟨v,fail,post⟩ := r.fail_run ok k pc (ready.keep head)
    obtain ⟨out,run,eq⟩ := loaded.wrapper.realize (head.append fail)
    subst v
    exact ⟨_,_,run,post,.failure ok⟩

#print axioms Trace.bound
#print axioms Request.run

end Crypto.BlsExpandMessageXmd.RISCV64
