import Proofs.BlsExpandMessageXmd.X86Run

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsExpandMessageXmd.X86_64

open Crypto.BlsXmd hiding Path
open Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.BlsXmd.ARM64 (Holds Writes)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.Kzg.Challenge.X86_64 (move_q lea_q store_imm_q store_reg_q move_imm_d)
open Crypto.X86_64 (dataAccesses operandAccess byteView_write64 byteView_write)
open Crypto.BlsXmd.ARM64 (headerMem encoded_packet header_frame)

open Crypto.BlsXmd.ARM64 (Same part_mem part_byte)

open Crypto.BlsXmd.ARM64 (read_slice addr_ne)
open Crypto.HMACSHA256.X86_64 (copyEvents copySteps)

variable {i k n : Nat}

open Crypto.X86_64 (read64_write64)

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

open Crypto.Reference (ByteList)

open Crypto.BlsXmd.ARM64 (append_byte)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)


open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller entered_caller_state
  caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory
  frame_saved_outside frame_saved_word saveSlots saveRegister returnCode popInstruction
  returnSlots restoreSlot pop_step release_step releaseFrame restoredState restored_stack_and_link
  restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)
variable {bytes : Val}

open Crypto.HMACSHA256 (BorrowedNative)
variable {base : Val}

variable {r : Request c s} {k : Request d t}

theorem SameRequest.worker (h : SameRequest r k) (ok : route s = .expand)
    (yes : route t = .expand) (l : Sent c s u) (a : Sent d t v) :
    WorkerPublic (r.input ok r.message) (r.input ok r.tag) u
      (k.input yes k.message) (k.input yes k.tag) v := by
  have eq := h.headers
  refine ⟨⟨h.image,h.base,?_,?_,?_,?_,?_,?_⟩,h.msgRegion,h.msgOffset,h.dstRegion,h.dstOffset,?_,?_⟩
  · change nested s = nested t
    rw [nested,nested,stack,stack,callerStack,callerStack,eq.sp]
  · change (⟨s.regs.get .rcx,r.scratch.extent⟩ : Region) = ⟨t.regs.get .rcx,k.scratch.extent⟩
    rw [← r.scratch.size,← k.scratch.size,show s.mem.readSize .q (s.regs.get .rcx) = _ from eq.workEq,eq.p3];rfl
  · change (⟨s.regs.get .r8,r.uniform.extent⟩ : Region) = ⟨t.regs.get .r8,k.uniform.extent⟩
    rw [← r.uniform.size,← k.uniform.size,show s.mem.readSize .q (s.regs.get .r8) = _ from eq.outputEq,eq.p4];rfl
  · exact congrArg BitVec.toNat eq.lenEq
  · exact r.message.count.symm.trans ((congrArg BitVec.toNat eq.msgEq).trans k.message.count)
  · exact r.tag.count.symm.trans ((congrArg BitVec.toNat eq.dstEq).trans k.tag.count)
  · rw [l.ret,a.ret];simp [target,start,h.base]
  · exact (l.args _ (by decide) (by decide) (by decide)).trans
      (eq.p2.trans (a.args _ (by decide) (by decide) (by decide)).symm)

theorem SameRequest.head (h : SameRequest r k) : headLog c s = headLog d t := by
  have eq := h.headers
  simp only [headLog,savedBase,eq.sp,eq.route_eq,target,start,h.base]
  cases route t <;> simp only [gateTrace,lengthTrace,countsTrace,fixedTrace,scratchTrace,
    outputTrace,lengthRows,countsRows,fixedRows,scratchRows,outputRows,eq.p0,eq.p1,eq.p2,eq.p3,eq.p4]

theorem Trace.public (same : SameRequest r k) (left : Trace r ev) (right : Trace k trace) :
    ev = trace := by
  have eq := same.headers.route_eq
  have base : target c = target d := by simp [target,start,same.base]
  have top : savedBase s = savedBase t := by rw [savedBase,savedBase,same.headers.sp]
  have sp : stack s = stack t := by rw [stack,stack,callerStack,callerStack,same.headers.sp]
  cases left with
  | failure no =>
    cases right with
    | success yes _ _ => exact False.elim (no (eq.trans yes))
    | failure _ =>
      simp only [same.head,failLog,eq,leaveLog,base,top]
  | success ok a x =>
    cases right with
    | failure no => exact False.elim (no (eq.symm.trans ok))
    | success yes b y =>
      have body := WorkerTrace.public (same.worker ok yes a b) x y
      simp only [same.head,jumpLog,sp,body.1,leaveLog,base,top]

#print axioms SameRequest.worker
#print axioms SameRequest.head
#print axioms Trace.public

end Crypto.BlsExpandMessageXmd.X86_64
