import Proofs.BlsXmd.RISCVAgain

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

def Plan.repeatLog (p : Plan c) :=
  let pc := addr c.base 504
  [[.fetch pc 2]] ++ mixTrace (pc+2) p.buf p.data 4 ++ [[.fetch (pc+66) 2]]

inductive LoopTrace (p : Plan c) : Nat → Events → Prop where
  | last {i h} (active : i < rounds p.n) (endAt : i+1 = rounds p.n)
      (call : HashLog p .block (33+p.suffix.size) h) :
      LoopTrace p i (p.indexLog ++ h ++ p.publishLog i)
  | more {i h rest} (next : i+1 < rounds p.n) (call : HashLog p .block (33+p.suffix.size) h)
      (tail : LoopTrace p (i+1) rest) :
      LoopTrace p i (p.indexLog ++ h ++ (p.publishLog i ++ p.repeatLog) ++ rest)

structure Complete (p : Plan c) (s : CPU) : Prop where
  stable : Stable p s
  pc : s.pc = addr c.base 572
  output : Published p s.mem (rounds p.n)

theorem Complete.encoded (h : Complete p s) :
    Crypto.HMACSHA256.EncodedByteList s.mem p.uniform.base
      (outputList p.uniform.bytes p.msg p.dst p.n) := by
  have bytes := h.output.bytes
  unfold Plan.bytes Plan.seed Plan.suffix at bytes
  rw [complete] at bytes
  refine Holds.encoded bytes h.output.size h.output.offset ?_
  rw [outputList,expansion_size]
  exact h.output.count

theorem Written.loop_log (w : Written p s i)
    (pc : s.pc = p.nextPC i) (more : i+1 < rounds p.n) :
    repeatEvents s = p.repeatLog := by
  simp only [repeatEvents,pc,Plan.nextPC,if_pos more,w.stable.work,w.stable.data]
  rfl

theorem RoundStart.finish {s : CPU} {i : Nat} (h : RoundStart p (c.cpu s) i) (loaded : ReadyCode c s) :
    ∃ t events, Path c s events t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      Complete p (c.cpu t) ∧ LoopTrace p i events := by
  obtain ⟨hashed,log,first,f,ready,call⟩ := h.hash loaded
  have code := loaded.keep first
  obtain ⟨after,copy,g,w,pc⟩ := ready.publish code.worker_view
  by_cases more : i+1 < rounds p.n
  · obtain ⟨step,k,next⟩ := w.again pc more (code.worker_view.keep copy)
    rw [w.loop_log pc more] at step
    obtain ⟨mid,path,eq⟩ := code.realize (copy.append step)
    have frame := (f.trans g).trans k
    rw [eq] at next frame
    obtain ⟨final,tail,run,saved,done,trace⟩ := next.finish (code.keep path)
    exact ⟨final,_,(first.append path).append run,frame.trans saved,done,.more more call trace⟩
  · have active := w.active
    have ending : i+1 = rounds p.n := by omega
    rw [Plan.nextPC,if_neg more] at pc
    have payload := w.output
    rw [ending] at payload
    obtain ⟨out,path,eq⟩ := code.realize copy
    subst after
    exact ⟨out,_,first.append path,f.trans g,⟨w.stable,pc,payload⟩,.last active ending call⟩
termination_by rounds p.n - i
decreasing_by omega

theorem Plan.publish_count (p : Plan c) (i : Nat) :
    (p.publishLog i).length ≤ 201 := by
  simp only [Plan.publishLog,Plan.outputLog,List.length_append,event_count]
  have clip : (p.clipLog i).length ≤ 7 := by
    unfold Plan.clipLog Plan.selectLog
    split <;> simp [measureEvents,publishEvents]
  change (p.clipLog i).length+(1+6*amount p.n i)+1 ≤ 201
  have h : amount p.n i ≤ 32 := Nat.min_le_right _ _
  omega

noncomputable def Plan.roundCost (p : Plan c) :=
  6+6*p.suffix.size+p.cost .block (33+p.suffix.size)+201+18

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
    have rep : p.repeatLog.length = 18 := rfl
    simp only [List.length_append,p.index_length,rep]
    have cap : 6+6*p.suffix.size+h.length+((p.publishLog i).length+18) ≤ p.roundCost := by
      unfold Plan.roundCost
      have hb := call.bound
      have count := p.publish_count i
      omega
    omega

variable {d : Context} {q : Plan d}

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
  simp only [Plan.indexLog,Plan.data,Plan.buf,h.work,h.base,h.suffix]

theorem SamePublic.output (h : SamePublic p q) (i : Nat) : p.publishLog i = q.publishLog i := by
  simp only [Plan.publishLog,Plan.outputLog,Plan.clipLog,Plan.selectLog,h.base,h.uniform,h.n,h.work]

theorem SamePublic.again (h : SamePublic p q) : p.repeatLog = q.repeatLog := by
  simp only [Plan.repeatLog,Plan.data,Plan.buf,h.base,h.work]

theorem SamePublic.cost (_h : SamePublic p q) (site : HashSite) (n : Nat) :
    p.cost site n = q.cost site n := by
  rfl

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
#print axioms Written.loop_log
#print axioms RoundStart.finish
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

end Crypto.BlsXmd.RISCV64
