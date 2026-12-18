import Proofs.BlsXmd.X86Append
import Proofs.BlsXmd.X86Again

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

variable {events : List Event}

inductive LoopTrace (p : Plan c) : Nat → List Event → Prop where
  | last {i h} (active : i < rounds p.n) (endAt : i+1 = rounds p.n)
      (call : HashLog p .block (33+p.suffix.size) h) :
      LoopTrace p i (p.indexLog ++ h ++ p.publishLog i)
  | more {i h rest} (next : i+1 < rounds p.n) (call : HashLog p .block (33+p.suffix.size) h)
      (tail : LoopTrace p (i+1) rest) :
      LoopTrace p i (p.indexLog ++ h ++ (p.publishLog i ++ p.repeatLog) ++ rest)

structure Complete (p : Plan c) (s : Cpu) : Prop where
  stable : Stable p s
  live : s.ms = none
  pc : s.rip = addr c.base 592
  output : Published p (byteView s.mem) (rounds p.n)

theorem Complete.encoded (h : Complete p s) :
    Crypto.HMACSHA256.EncodedByteList (byteView s.mem) p.uniform.base
      (outputList p.uniform.bytes p.msg p.dst p.n) := by
  have bytes := h.output.bytes
  unfold Plan.bytes Plan.seed Plan.suffix at bytes
  rw [complete] at bytes
  refine Holds.encoded bytes h.output.size h.output.offset ?_
  rw [outputList,expansion_size]
  exact h.output.count


theorem RoundStart.finish {s : Cpu} {i : Nat} (h : RoundStart p s i) (loaded : Loaded c s) :
    ∃ t events, Path c s events t ∧ Frame p s t ∧ Complete p t ∧ LoopTrace p i events := by
  obtain ⟨hashed,log,first,f,call,ready⟩ := h.hash loaded
  have code := loaded.keep first
  obtain ⟨after,copy,g,w,pc⟩ := ready.publish code
  by_cases more : i+1 < rounds p.n
  · obtain ⟨mid,back,k,next⟩ := w.resume pc more (code.keep copy)
    have path := copy.append back
    have frame := (f.trans g).trans k
    obtain ⟨final,tail,run,saved,done,trace⟩ := next.finish (code.keep path)
    exact ⟨final,_,(first.append path).append run,frame.trans saved,done,.more more call trace⟩
  · have active := w.active
    have ending : i+1 = rounds p.n := by omega
    rw [Plan.nextPC,if_neg more] at pc
    have payload := w.output
    rw [ending] at payload
    exact ⟨after,_,first.append copy,f.trans g,⟨w.stable,w.live,pc,payload⟩,.last active ending call⟩
termination_by rounds p.n - i
decreasing_by omega

theorem Plan.index_length (p : Plan c) : p.indexLog.length = 10 + p.suffix.size := by
  rw [Plan.indexLog,List.length_append,suffix_sizeLog]
  have : p.indexStart.length = 4 := rfl
  omega

theorem Plan.publish_count (p : Plan c) (i : Nat) : (p.publishLog i).length ≤ 44 := by
  rw [Plan.publishLog,List.length_append,List.length_append,Plan.outputLog,copy_length]
  change p.clipLog.length+(amount p.n i+1)+2 ≤ 44
  have : p.clipLog.length = 9 := rfl
  have h : amount p.n i ≤ 32 := Nat.min_le_right _ _
  omega

def Plan.roundCost (p : Plan c) := 10+p.suffix.size+p.cost (33+p.suffix.size)+44+14

theorem LoopTrace.bound (trace : LoopTrace p i events) :
    events.length ≤ (rounds p.n - i)*p.roundCost := by
  induction trace with
  | @last i h active endAt call =>
    rw [show rounds p.n - i = 1 by omega,Nat.one_mul,List.length_append,List.length_append,
      p.index_length,Plan.roundCost]
    have := call.bound
    have := p.publish_count i
    omega
  | @more i h tail next call rest ih =>
    have step : rounds p.n - i = (rounds p.n - (i+1))+1 := by omega
    rw [step,Nat.add_mul,Nat.one_mul]
    have rep : p.repeatLog.length = 14 := rfl
    simp only [List.length_append,p.index_length,rep]
    have cap : 10+p.suffix.size+h.length+((p.publishLog i).length+14) ≤ p.roundCost := by
      unfold Plan.roundCost
      have hb := call.bound
      have count := p.publish_count i
      omega
    omega

structure SamePublic (p : Plan c) (q : Plan d) : Prop where
  image : c.image = d.image
  base : c.base = d.base
  sp : p.sp = q.sp
  work : p.work = q.work
  uniform : p.uniform = q.uniform
  n : p.n = q.n
  msg : p.msg.size = q.msg.size
  dst : p.dst.size = q.dst.size

theorem SamePublic.suffix (h : SamePublic p q) : p.suffix.size = q.suffix.size := by
  simp only [Plan.suffix,tagged,ByteArray.size_append,tag_size,h.dst]

theorem SamePublic.buffer (h : SamePublic p q) : p.buf = q.buf := by rw [Plan.buf,Plan.buf,h.work]


theorem SamePublic.index (h : SamePublic p q) : p.indexLog = q.indexLog := by
  simp only [Plan.indexLog,Plan.indexStart,suffixLog,h.sp,h.work,h.base,h.suffix]

theorem SamePublic.output (h : SamePublic p q) (i : Nat) : p.publishLog i = q.publishLog i := by
  simp only [Plan.publishLog,Plan.outputLog,Plan.clipLog,h.sp,h.base,h.uniform,h.n,h.work]

theorem SamePublic.again (h : SamePublic p q) : p.repeatLog = q.repeatLog := by
  simp only [Plan.repeatLog,Plan.mixLog,h.sp,h.base,h.buffer]

theorem SamePublic.cost (h : SamePublic p q) (n : Nat) : p.cost n = q.cost n := by
  rw [Plan.cost,Plan.cost,h.image]

theorem SamePublic.round_bound (h : SamePublic p q) : p.roundCost = q.roundCost := by
  simp only [Plan.roundCost,h.cost,h.suffix]

theorem SamePublic.block (h : SamePublic p q) (one : HashLog p .block (33+p.suffix.size) events)
    (two : HashLog q .block (33+q.suffix.size) trace) : events = trace := by
  rw [h.suffix] at one
  exact one.public two h.image h.base h.sp h.work

theorem LoopTrace.public (h : SamePublic p q) (left : LoopTrace p i events)
    (right : LoopTrace q i trace) : events = trace := by
  induction left generalizing trace with
  | last _ finish call =>
    rw [h.n] at finish
    cases right with
    | last _ _ other => rw [h.index,h.block call other,h.output]
    | more next _ _ => omega
  | more active call _ ih =>
    rw [h.n] at active
    cases right with
    | last _ endAt _ => omega
    | more _ other rest => rw [h.index,h.block call other,h.output,h.again,ih rest]

#print axioms Complete.encoded
#print axioms RoundStart.finish
#print axioms Plan.index_length
#print axioms Plan.publish_count
#print axioms LoopTrace.bound
#print axioms SamePublic.suffix
#print axioms SamePublic.buffer
#print axioms SamePublic.index
#print axioms SamePublic.output
#print axioms SamePublic.again
#print axioms SamePublic.cost
#print axioms SamePublic.round_bound
#print axioms SamePublic.block
#print axioms LoopTrace.public

end Crypto.BlsXmd.X86_64
