import Proofs.BlsXmd.ARMAgain

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

def Plan.repeatLog (p : Plan c) :=
  let pc := addr c.base 492
  [⟨pc,pc+4,p.sp,p.sp,[]⟩] ++ mixTrace (pc+4) p.sp p.buf p.data 4 ++
    [⟨pc+68,pc+(-124#64),p.sp,p.sp,[]⟩]

inductive LoopTrace (p : Plan c) : Nat → List InstructionObservation → Prop where
  | last {i h} (active : i < rounds p.n) (endAt : i+1 = rounds p.n)
      (call : HashLog p .block (33+p.suffix.size) h) :
      LoopTrace p i (p.indexLog ++ h ++ p.publishLog i)
  | more {i h rest} (next : i+1 < rounds p.n) (call : HashLog p .block (33+p.suffix.size) h)
      (tail : LoopTrace p (i+1) rest) :
      LoopTrace p i (p.indexLog ++ h ++ (p.publishLog i ++ p.repeatLog) ++ rest)

structure Complete (p : Plan c) (s : CPU) : Prop where
  stable : Stable p s
  pc : s.pc = addr c.base 564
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
  simp only [repeatEvents,pc,Plan.nextPC,if_pos more,w.stable.stack,w.stable.work,w.stable.data]
  rfl

theorem RoundStart.finish {s : CPU} {i : Nat} (h : RoundStart p (c.cpu s) i) (loaded : ReadyCode c s) :
    ∃ t events, c.Path s events t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      Complete p (c.cpu t) ∧ LoopTrace p i events := by
  obtain ⟨hashed,log,first,f,ready,call⟩ := h.hash loaded
  have code := loaded.keep first
  obtain ⟨after,copy,g,w,pc⟩ := ready.publish code.worker_view
  by_cases more : i+1 < rounds p.n
  · obtain ⟨step,k,next⟩ := w.again pc more (copy.keeps_code code.worker_view)
    rw [w.loop_log pc more] at step
    obtain ⟨mid,path,eq⟩ := c.lift (copy.append step)
    have frame := (f.trans g).trans k
    rw [eq] at next frame
    obtain ⟨final,tail,run,saved,done,trace⟩ := next.finish (code.keep path)
    exact ⟨final,_,(first.append path).append run,frame.trans saved,done,.more more call trace⟩
  · have active := w.active
    have ending : i+1 = rounds p.n := by omega
    rw [Plan.nextPC,if_neg more] at pc
    have payload := w.output
    rw [ending] at payload
    obtain ⟨out,path,eq⟩ := c.lift copy
    subst after
    exact ⟨out,_,first.append path,f.trans g,⟨w.stable,pc,payload⟩,.last active ending call⟩
termination_by rounds p.n - i
decreasing_by omega

theorem Plan.publish_count (p : Plan c) (i : Nat) :
    (p.publishLog i).length ≤ 138 := by
  simp only [Plan.publishLog,Plan.outputLog,List.length_append,event_count]
  change 7+(1+4*amount p.n i)+2 ≤ 138
  have h : amount p.n i ≤ 32 := Nat.min_le_right _ _
  omega

noncomputable def Plan.roundCost (p : Plan c) :=
  5+4*p.suffix.size+p.cost .block (33+p.suffix.size)+138+18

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
    have cap : 5+4*p.suffix.size+h.length+((p.publishLog i).length+18) ≤ p.roundCost := by
      unfold Plan.roundCost
      have hb := call.bound
      have count := p.publish_count i
      omega
    omega

#print axioms Complete.encoded
#print axioms Written.loop_log
#print axioms RoundStart.finish
#print axioms Plan.publish_count
#print axioms LoopTrace.bound

end Crypto.BlsXmd.ARM64
