import Proofs.BlsExpandMessageXmd.X86Post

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

def reportCode (k : Route) := if k = .length then badLength else noSpace

def failLog (c : Context) (s : Cpu) :=
  let pos := destination (route s)
  record (addr (target c) pos) (reportCode (route s)) [[]] ++ leaveLog c s (pos+5)

theorem report_checks (no : route s ≠ .expand) :
    checkSequence .wrapper (destination (route s)) (reportCode (route s)) = true ∧
    checkSequence .wrapper (destination (route s)+5) exitOuter = true ∧
    reportCode (route s) = [⟨.mov .d (.reg .rax) (.imm (route s).code),5⟩] ∧
    ((route s).code.setWidth 32).setWidth 64 = (route s).code := by
  generalize route s = k at no ⊢
  cases k
  · exact ⟨checked_badLength_78,checked_exitOuter_83,rfl,rfl⟩
  all_goals first | contradiction | exact ⟨checked_noSpace_98,checked_exitOuter_103,rfl,rfl⟩

theorem Request.fail_run (r : Request c s) (no : route s ≠ .expand) (k : Kept (front s) t)
    (pc : t.rip = addr (target c) (destination (route s))) (code : Ready c t) :
    ∃ out, Path c t (failLog c s) out ∧ Post r out := by
  obtain ⟨check,ret,op,small⟩ := report_checks no
  have run : X86.run (reportCode (route s)) t = reported s t := by
    rw [op]
    simp only [X86.run,List.foldl_cons,List.foldl_nil,move_imm_d _ _ _ _ k.live,small]
    rfl
  have seen : rangeEvents (reportCode (route s)) t = record t.rip (reportCode (route s)) [[]] := by
    rw [op];rfl
  have first := code.recorded check pc (by rw [run];exact k.live) seen (by simp)
  rw [run,pc] at first
  have next : (reported s t).rip = addr (target c) (destination (route s)+5) := by
    change t.rip+5#64 = _
    rw [pc,addr,addr,BitVec.add_assoc,BitVec.ofNat_add]
  obtain ⟨_,last,result⟩ := (r.reject no k).leave (code.keep first) ret next
  exact ⟨_,first.append last,result⟩

structure LoadedBoth (c : Context) (s : Cpu) : Prop where
  worker : Loaded c s
  wrapper : Ready c s

inductive Trace (r : Request c s) : List Event → Prop where
  | failure (no : route s ≠ .expand) : Trace r (headLog c s ++ failLog c s)
  | success (ok : route s = .expand) {entry : Cpu} (sent : Sent c s entry) {body : List Event}
      (trace : WorkerTrace (r.plan ok) (r.input ok r.message) (r.input ok r.tag) entry body) :
      Trace r (headLog c s ++ jumpLog c s ++ body ++ leaveLog c s 63)

def Request.bound (r : Request c s) :=
  if ok : route s = .expand then 29+(r.plan ok).workerCost else 29

theorem Trace.bound {r : Request c s} (tr : Trace r ev) : ev.length ≤ r.bound := by
  have h : (headLog c s).length ≤ 20 := by
    rw [headLog,List.length_append]
    change 7+_ ≤ 20
    have := gate_length (target c) s (route s)
    omega
  cases tr with
  | failure no =>
    rw [Request.bound,dif_neg no,List.length_append]
    have len : (failLog c s).length = 9 := by
      unfold failLog reportCode
      split <;> rfl
    omega
  | @success ok _ _ body worker =>
    rw [Request.bound,dif_pos ok,List.length_append,List.length_append,List.length_append]
    change (headLog c s).length+1+body.length+8 ≤ _
    have := worker.bound
    omega

theorem Request.run (r : Request c s) (loaded : LoadedBoth c s) :
    ∃ out log, Path c s log out ∧ Post r out ∧ Trace r log := by
  obtain ⟨t,head,k,pc⟩ := r.head loaded.wrapper
  by_cases ok : route s = .expand
  · rw [ok] at pc
    obtain ⟨step,sent⟩ := r.send k pc (loaded.wrapper.keep head) (loaded.worker.keep head)
      (head.df.trans r.direction)
    have first := head.append step
    obtain ⟨_,_,middle,post,trace⟩ := (r.worker ok sent loaded.wrapper).worker (loaded.worker.keep first)
    have path := first.append middle
    have leaving := r.accept ok sent post
    obtain ⟨_,last,result⟩ := leaving.leave (loaded.wrapper.keep path) checked_exitOuter_63
      (post.abi.pc.trans sent.ret)
    exact ⟨_,_,path.append last,result,.success ok sent trace⟩
  · obtain ⟨_,fail,post⟩ := r.fail_run ok k pc (loaded.wrapper.keep head)
    exact ⟨_,_,head.append fail,post,.failure ok⟩

#print axioms report_checks
#print axioms Request.fail_run
#print axioms Trace.bound
#print axioms Request.run

end Crypto.BlsExpandMessageXmd.X86_64
