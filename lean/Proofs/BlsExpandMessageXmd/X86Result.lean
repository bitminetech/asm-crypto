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

theorem real_frame {r : Region} {m : Mem} (owns : ∀ q, r.Contains q → c.sc.exclusive q)
    (same : Same (byteView s.mem) (byteView t.mem) r)
    (mem : KeepsBorrowed c.sc t.mem.read m.read) : Same (byteView s.mem) (byteView m) r :=
  same.trans (fun q h => view_cell (mem q (.inr (owns q h))))

def Request.reference (r : Request c s) :=
  result r.message.value.bytes r.tag.value.bytes (len s).toNat r.scratch.extent r.uniform.extent

theorem Request.status (r : Request c s) : (route s).code = r.reference.1 := by
  rw [route_code,msg,dst,work,outSize,r.message.count,r.tag.count,r.scratch.size,r.uniform.size]
  rfl

theorem Request.success (r : Request c s) (ok : route s = .expand) :
    r.reference = (0,some r.output.bytes) ∧ r.output.WellFormed := by
  obtain ⟨lenOK,scratchOK,capacity⟩ := r.enough.mp ok
  exact ⟨BlsXmd.success _ _ _ _ _ lenOK scratchOK capacity,output_valid capacity⟩

theorem Request.failure (r : Request c s) (no : route s ≠ .expand) :
    r.reference.1 ≠ 0 ∧ r.reference.2 = none := by
  have code : r.reference.1 ≠ 0 := by
    rw [← r.status]
    generalize route s = x at no ⊢
    cases x <;> first | contradiction | decide
  exact ⟨code,if_neg code⟩

structure Result (r : Request c s) (out : Cpu) : Prop extends Return c s out r.reference.1 where
  value : match r.reference.2 with
    | some bytes =>
      let v : ByteList := ⟨r.uniform.extent,24,bytes⟩
      v.WellFormed ∧ EncodedByteList (byteView out.mem) r.uniform.region.base v
    | none => Same (byteView s.mem) (byteView out.mem) r.uniform.region ∧ Same (byteView s.mem) (byteView out.mem) r.scratch.region
  enough : (len s).toNat ≤ maxLength →
    required r.message.value.bytes.size r.tag.value.bytes.size ≤ r.scratch.extent →
    24+(len s).toNat ≤ r.uniform.extent → out.regs.get .rax = 0

theorem Post.transport {r : Request c s} (post : Post r t)
    (path : Path c s ev t) {m : Mem} (mem : KeepsBorrowed c.sc t.mem.read m.read) :
    Result r {t with mem := m} := by
  have ret : Return c s {t with mem := m} r.reference.1 := Path.result path mem
    (post.status.trans r.status) post.abi
  refine ⟨ret,?_,?_⟩
  · by_cases ok : route s = .expand
    · obtain ⟨ref,valid⟩ := r.success ok
      rw [ref]
      have enc := post.good ok
      exact ⟨valid,enc.preserved valid (Nat.le_refl r.uniform.extent) r.uniform.valid
        (fun q h => view_cell (mem q (.inr (r.uniform.held q h))))⟩
    · rw [(r.failure ok).2]
      obtain ⟨out,work⟩ := post.failed ok
      exact ⟨real_frame r.uniform.held out mem,real_frame r.scratch.held work mem⟩
  · intro lenOK workOK outOK
    have ok := r.enough.mpr ⟨lenOK,workOK,outOK⟩
    rw [ret.status,(r.success ok).1]

#print axioms real_frame
#print axioms Request.status
#print axioms Request.success
#print axioms Request.failure
#print axioms Post.transport

end Crypto.BlsExpandMessageXmd.X86_64
