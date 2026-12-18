import Proofs.BlsExpandMessageXmd.RISCVRun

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

variable {r : Request c s} {k : Request d t}

theorem SameRequest.worker (h : SameRequest r k) (ok : route s = .expand)
    (yes : route t = .expand) (l : Sent c s u) (a : Sent d t v) :
    WorkerPublic (r.input ok r.message) (r.input ok r.tag) u
      (k.input yes k.message) (k.input yes k.tag) v := by
  have eq := h.headers
  refine ⟨⟨h.image,h.base,?_,?_,?_,?_,?_,?_⟩,h.msgRegion,h.msgOffset,h.dstRegion,h.dstOffset,?_,?_⟩
  · change nested s = nested t
    rw [nested,nested,eq.sp]
  · change (⟨s.reg 13#5,r.scratch.extent⟩ : Region) = ⟨t.reg 13#5,k.scratch.extent⟩
    rw [← r.scratch.size,← k.scratch.size,show s.mem.read64 (s.reg 13#5) = _ from eq.workEq,eq.p3];rfl
  · change (⟨s.reg 14#5,r.uniform.extent⟩ : Region) = ⟨t.reg 14#5,k.uniform.extent⟩
    rw [← r.uniform.size,← k.uniform.size,show s.mem.read64 (s.reg 14#5) = _ from eq.outputEq,eq.p4];rfl
  · exact congrArg BitVec.toNat eq.lenEq
  · exact r.message.count.symm.trans ((congrArg BitVec.toNat eq.msgEq).trans k.message.count)
  · exact r.tag.count.symm.trans ((congrArg BitVec.toNat eq.dstEq).trans k.tag.count)
  · rw [l.ra,a.ra,Crypto.BlsExpandMessageXmd.RISCV64.link,Crypto.BlsExpandMessageXmd.RISCV64.link,target,target,h.base]
  · exact (l.args _ (by decide) (by decide)).trans
      (eq.p2.trans (a.args _ (by decide) (by decide)).symm)

theorem SameRequest.head (h : SameRequest r k) : headLog c s = headLog d t := by
  have eq := h.headers
  rw [headLog,headLog,eq.pc,eq.sp,eq.route_eq,target,target,h.base]
  cases route t <;> simp only [gateTrace,lengthTrace,countsTrace,fixedTrace,scratchTrace,
    outputTrace,eq.p0,eq.p1,eq.p2,eq.p3,eq.p4]

theorem Trace.public (same : SameRequest r k) (left : Trace r events) (right : Trace k trace) :
    events = trace := by
  have eq := same.headers.route_eq
  have base : target c = target d := by rw [target,target,same.base]
  have top : slots s = slots t := by rw [slots,slots,same.headers.sp]
  cases left with
  | failure no =>
    cases right with
    | success yes _ _ _ => exact False.elim (no (eq.trans yes))
    | failure _ =>
      simp only [same.head,failLog,eq,leaveLog,base,top]
  | success ok a l x =>
    cases right with
    | failure no => exact False.elim (no (eq.symm.trans ok))
    | success yes b g y =>
      have body := WorkerTrace.public (same.worker ok yes a b) (r.worker ok a) (k.worker yes b) l g x y
      simp only [same.head,jumpLog,body.1,leaveLog,base,top]

#print axioms SameRequest.worker
#print axioms SameRequest.head
#print axioms Trace.public

end Crypto.BlsExpandMessageXmd.RISCV64
