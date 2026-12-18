import Proofs.BlsXmd.X86Enter

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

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

variable {p : Plan c} {q : Plan d} {i k n : Nat}

open Crypto.X86_64 (read64_write64)

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

open Crypto.Reference (ByteList)

open Crypto.BlsXmd.ARM64 (append_byte)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
variable {msg : Input p p.msg} {dst : Input p p.dst}

open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller entered_caller_state
  caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory
  frame_saved_outside frame_saved_word saveSlots saveRegister returnCode popInstruction
  returnSlots restoreSlot pop_step release_step releaseFrame restoredState restored_stack_and_link
  restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)
variable {bytes : Val}

def zeroStatus (s : Cpu) : Cpu := {s with regs := s.regs.set .rax 0#64,rip := s.rip+5#64}

theorem status_run (live : s.ms = none) : X86.run success s = zeroStatus s ∧
    rangeEvents success s = record s.rip success [[]] := by
  simp [success,X86.run,move_imm_d _ _ _ _ live,zeroStatus,rangeEvents,
    record,localAccesses,dataAccesses,operandAccess]

structure WorkerPost (p : Plan c) (s t : Cpu) : Prop where
  output : EncodedByteList (byteView t.mem) p.uniform.base (outputList p.uniform.bytes p.msg p.dst p.n)
  success : t.regs.get .rax = 0#64
  abi : Returned s t
  unchanged : Outside p s t

def Plan.exitLog (p : Plan c) :=
  record (addr c.base 592) success [[]] ++ record (addr c.base 597) exitWorker (loadRows (p.sp+24#64))

theorem Enter.finish (r : Enter p msg dst s) (f : Frame p (entered s) t) (h : Complete p t)
    (loaded : Loaded c t) : ∃ out, Path c t p.exitLog out ∧ WorkerPost p s out := by
  obtain ⟨run,seen⟩ := status_run h.live
  have path := loaded.worker.recorded (checked_success_592 c.image) h.pc
    (by rw [run];exact h.live) seen (by simp)
  rw [run,h.pc] at path
  have pc : (zeroStatus t).rip = addr c.base 597 := by
    change t.rip+5#64 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  have sp : (zeroStatus t).regs.get .rsp + 24#64 = savedBase s := by
    rw [zeroStatus,Regs.get_set_ne _ _ _ _ (by decide),h.stable.stack,r.base]
  have keep := f.saved
  rw [entered,entered_mem,r.spills] at keep
  obtain ⟨ret,abi,status,mem⟩ := r.saved.restore (loaded.worker.keep path)
    (checked_exitWorker_597 c.image) pc h.live sp keep
  rw [pc,← r.base] at ret
  refine ⟨_,path.append ret,?_,?_,abi,?_⟩
  · rw [mem];exact h.encoded
  · rw [status,zeroStatus,Regs.get_set_same]
  · intro z a b d e
    rw [mem];exact (r.away a).trans (f.away z a b d e)

def WorkerTrace (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : Cpu) (events : List Event) : Prop :=
  ∃ body, BodyTrace p msg dst body ∧
    events = p.entryLog dst (s.regs.get .rdx) ++ body ++ p.exitLog

def Plan.workerCost (p : Plan c) := 18+p.bodyCost+9

theorem WorkerTrace.bound (h : WorkerTrace p msg dst s ev) : ev.length ≤ p.workerCost := by
  obtain ⟨body,tr,rfl⟩ := h
  rw [List.length_append,List.length_append,Plan.workerCost]
  change 18+body.length+9 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_left tr.bound _) _

theorem Enter.worker (r : Enter p msg dst s) (loaded : Loaded c s) :
    ∃ t log, Path c s log t ∧ WorkerPost p s t ∧ WorkerTrace p msg dst s log := by
  obtain ⟨_,head,f,tag,literal⟩ := r.enter loaded
  obtain ⟨_,body,middle,g,done,tr⟩ := tag.body literal (loaded.keep head)
  have path := head.append middle
  obtain ⟨_,tail,result⟩ := r.finish (f.trans g) done (loaded.keep path)
  exact ⟨_,_,path.append tail,result,body,tr,rfl⟩

variable {dst' : Input q q.dst} {msg' : Input q q.msg}

structure WorkerPublic (lhsmsg : Input p p.msg) (lhsdst : Input p p.dst) (s : Cpu)
    (msg' : Input q q.msg) (dst' : Input q q.dst) (t : Cpu) : Prop extends SamePublic p q where
  msgReg : lhsmsg.region = msg'.region
  msgOff : lhsmsg.offset = msg'.offset
  dstReg : lhsdst.region = dst'.region
  dstOff : lhsdst.offset = dst'.offset
  ret : link s = link t
  length : s.regs.get .rdx = t.regs.get .rdx

theorem WorkerTrace.public (same : WorkerPublic msg dst s msg' dst' t)
    (l : WorkerTrace p msg dst s ev) (r : WorkerTrace q msg' dst' t trace) :
    ev = trace ∧ p.workerCost = q.workerCost := by
  obtain ⟨_,body,rfl⟩ := l
  obtain ⟨_,body',rfl⟩ := r
  obtain ⟨eq,cost⟩ := BodyTrace.public same.toSamePublic same.msgReg same.msgOff same.dstReg same.dstOff body body'
  simp only [eq,Plan.entryLog,Plan.argLog,Input.testLog,Plan.exitLog,same.base,same.sp,same.length,
    same.uniform,same.dstReg,Plan.workerCost,cost,and_self]

#print axioms status_run
#print axioms Enter.finish
#print axioms WorkerTrace.bound
#print axioms Enter.worker
#print axioms WorkerTrace.public

end Crypto.BlsXmd.X86_64
