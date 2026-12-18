import Proofs.BlsExpandMessageXmd.X86Bind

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

def Request.output (r : Request c s) :=
  outputList r.uniform.extent r.message.value.bytes r.tag.value.bytes (len s).toNat

structure Payload (r : Request c s) (t : Cpu) : Prop where
  status : t.regs.get .rax = (route s).code
  good : route s = .expand → EncodedByteList (byteView t.mem) r.uniform.region.base r.output
  failed : route s ≠ .expand →
    Same (byteView s.mem) (byteView t.mem) r.uniform.region ∧
    Same (byteView s.mem) (byteView t.mem) r.scratch.region

structure Post (r : Request c s) (t : Cpu) : Prop extends Payload r t where
  abi : Returned s t

structure Leaving (r : Request c s) (t : Cpu) : Prop extends Payload r t where
  live : t.ms = none
  sp : t.regs.get .rsp = stack s
  keep : Same (saved s) (byteView t.mem) (savedRegion s)

variable {r : Request c s}

def leaveLog (c : Context) (s : Cpu) (off : Nat) :=
  record (addr (target c) off) exitOuter (loadRows (savedBase s))

theorem Leaving.leave (h : Leaving r t) (loaded : Ready c t)
    (check : checkSequence .wrapper off exitOuter = true) (pc : t.rip = addr (target c) off) :
    ∃ out, Path c t (leaveLog c s off) out ∧ Post r out := by
  have sp : t.regs.get .rsp + 8#64 = savedBase s := by
    rw [h.sp,stack,callerStack,BitVec.sub_add_cancel,savedBase]
  obtain ⟨path,ret,status,mem⟩ := r.stackAuth.restore loaded check pc h.live sp h.keep
  rw [pc] at path
  refine ⟨_,path,⟨status.trans h.status,?_,?_⟩,ret⟩
  · rw [mem];exact h.good
  · rw [mem];exact h.failed

theorem Request.accept (r : Request c s) (ok : route s = .expand) (st : Sent c s t)
    (post : WorkerPost (r.plan ok) t u) : Leaving r u := by
  have first := st.kept r r.ownInner
  rw [front,entered_mem] at first
  have keep := post.unchanged (savedRegion s) r.ownInner r.ownStack r.ownWork r.ownOutput
  refine ⟨⟨?_,fun _ => post.output,fun no => False.elim (no ok)⟩,
    post.abi.live,?_,first.trans keep⟩
  · rw [ok];exact post.success
  · rw [post.abi.stack,st.sp,BitVec.sub_add_cancel]

def reported (s t : Cpu) :=
  {t with regs := t.regs.set .rax (route s).code,rip := t.rip+5#64}

theorem Request.reject (r : Request c s) (no : route s ≠ .expand) (k : Kept (front s) t) :
    Leaving r (reported s t) := by
  have mem : byteView (reported s t).mem = Crypto.BlsXmd.X86_64.saved s := by
    rw [reported,k.mem,front,entered_mem]
  refine ⟨⟨?_,fun ok => False.elim (no ok),?_⟩,k.live,?_,?_⟩
  · rw [reported,Regs.get_set_same]
  · rw [mem]
    exact fun _ => ⟨r.stackAuth.away (fun q h => r.ownOutput q h.symm),
      r.stackAuth.away (fun q h => r.ownWork q h.symm)⟩
  · rw [reported,Regs.get_set_ne _ _ _ _ (by decide),k.stack]
  · rw [mem];exact Same.refl _ _

#print axioms Leaving.leave
#print axioms Request.accept
#print axioms Request.reject

end Crypto.BlsExpandMessageXmd.X86_64
