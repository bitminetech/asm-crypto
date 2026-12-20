import Proofs.BlsFp2NegLegacy.X86Path
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.BlsFp2NegLegacy.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses
  caller_enter_public caller_return_public)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp2Neg.X86_64 (keepPointers move move_effect lea_reg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state execute_append)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

private theorem wrapper_accesses (s : Cpu) (i : Instr) (wrapper : wrapperShape i = true) :
    Crypto.P256.ModAdd.X86_64.dataAccesses s i = ctrAccesses s i := by
  cases i with | mk op len =>
    cases op <;> simp [wrapperShape] at wrapper
    all_goals rfl

private theorem Replay.observation {s out : Cpu} {base : Val} {a : Authority}
    {bytes : List (Array UInt8)} {ops : List Instr} {e : List Event}
    (run : Replay bytes base a s ops e out) (wrapper : ops.all wrapperShape = true) :
    e = observations ops s := by
  induction run with
  | nil => rfl
  | @step s _ i tail events data _ _ _ seen _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at wrapper
    rw [wrapper_accesses s i wrapper.1] at seen
    simp only [observations, seen, Option.getD_some, ih wrapper.2]

private theorem copy_observations {s : Cpu} {ops : List Instr} (shape : ops.all wrapperShape = true) :
    observations ops s = Crypto.BlsG1Neg.X86_64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at shape
    have access : ctrAccesses s i = Crypto.BlsFpNeg.X86_64.localAccesses s i := by
      rcases i with ⟨op, len⟩
      cases op <;> simp [wrapperShape] at shape
      all_goals rfl
    rw [observations, Crypto.BlsG1Neg.X86_64.observations, access, ih shape.2]

open Crypto.BlsFp12Conjugate.X86_64 (src dst)

open Crypto.BlsFp2MulNr.X86_64 (copy copy_prefix temporary input output)
open Crypto.BlsFp12Conjugate.X86_64 (Copied)
open Crypto.BlsFp2Neg.X86_64 (argOffset)

variable {adx : Bool}

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  dst : output s = output t
  src : input s = input t
  link : s.mem.readSize .q (outerLink s).base = t.mem.readSize .q (outerLink t).base

private theorem remember_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations keepPointers s = observations keepPointers t := by
  have codeForm : keepPointers = [move .rbx .rdi, move .rbp .rsi] := rfl
  rw [codeForm]
  have noAccess (u : Cpu) (dst src : GPR) : ctrAccesses u (move dst src) = some [] := rfl
  simp (config := {decide := true}) [observations, noAccess, move_effect, liveS, liveT, pc]

private theorem enter_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    observations enter s = observations enter t := by
  rw [enter, observations_append, observations_append, caller_enter_public 56#64 4 pc sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  exact congrArg _ (remember_public (by
    rw [(entered_caller_state s 56#64 4).2.1, (entered_caller_state t 56#64 4).2.1, pc])
    ((entered_caller_state s 56#64 4).1.trans ls) ((entered_caller_state t 56#64 4).1.trans lt))

private theorem setup_public (high : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations (setupCopy high) s = observations (setupCopy high) t ∧
    observations (setupCall high) s = observations (setupCall high) t := by
  simp (config := {decide := true}) [setupCopy, setupCall, observations, ctrAccesses, lea_reg,
    ls, lt, pc, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

def atCopy (high : Bool) (u : Cpu) := execute (setupCopy high) u

theorem copy_start {s u : Cpu} {high : Bool} (r : Ready adx s high u) :
    let v := atCopy high u
    src v = input s + argOffset high ∧ dst v = temporary s ∧ v.rip = u.rip + 8#64 ∧
    v.ms = none ∧ Copied v (execute copy v) 6 := by
  obtain ⟨_, h⟩ := r.args
  obtain ⟨source, target, _, pc, live, _⟩ := start_copy high u h.live
  unfold atCopy
  refine ⟨?_, target.trans r.sp, pc, live, ?_⟩
  · rw [source, operand, r.src]
  · apply copy_prefix _ live _ _ _ 6 (by decide)
    · rw [target]; exact h.scratch
    · rw [source]; exact h.input
    · rw [target, source]; exact .inr h.separate

private theorem copy_observation (u : Cpu) (live : u.ms = none) :
    observations copy u = Crypto.BlsG1Neg.X86_64.copyEventsSeries u.rip (src u) (dst u) 6 :=
  (copy_observations (by decide +kernel)).trans (Crypto.BlsG1Neg.X86_64.copy_sequence_events 6 u live)

attribute [local irreducible] entered returned finished invoke prepared atCopy
set_option maxHeartbeats 6000000 in
theorem public_segment {s t u v : Cpu} {high : Bool} {a b : Authority} {x y : Events}
    (bs : Boundary adx s) (bt : Boundary adx t) (same : SamePublic s t)
    (p : Ready adx s high u) (q : Ready adx t high v)
    (one : Segment adx s a high u x) (two : Segment adx t b high v y) :
    x.all = y.all := by
  obtain ⟨_, hs⟩ := p.args
  obtain ⟨_, ht⟩ := q.args
  have pc : u.rip = v.rip := by rw [hs.pc, ht.pc, same.pc]
  have frame : temporary s = temporary t := congrArg (· - 104#64) same.sp
  have setup : x.setup = y.setup := by
    have shape : (prepare high).all wrapperShape = true := by cases high <;> decide +kernel
    rw [Replay.observation one.setup shape, Replay.observation two.setup shape, prepare_split,
      observations_append, observations_append, observations_append, observations_append, execute_append, execute_append]
    obtain ⟨srcU, dstU, pcU, liveU, effU⟩ := copy_start p
    obtain ⟨srcV, dstV, pcV, liveV, effV⟩ := copy_start q
    have after : (execute copy (atCopy high u)).rip = (execute copy (atCopy high v)).rip := by
      rw [effU.pc, effV.pc, pcU, pcV, pc]
    have mid : observations copy (atCopy high u) = observations copy (atCopy high v) := by
      rw [copy_observation _ liveU, copy_observation _ liveV, pcU, pcV, pc, srcU, srcV, same.src,
        dstU, dstV, frame]
    have last := (setup_public high after effU.live effV.live).2
    rw [atCopy, atCopy] at last mid
    rw [(setup_public high pc hs.live ht.live).1, mid, last]
  obtain ⟨pa, la, ia, oa, sa, ja, ra, _⟩ := invoke_state bs p
  obtain ⟨pb, lb, ib, ob, sb, jb, rb, _⟩ := invoke_state bt q
  have jump : x.jump = y.jump := by
    rw [one.jump, two.jump, callEvent, callEvent, ja, jb, same.pc, ra, rb, frame]
  have leaf : x.leaf = y.leaf := by
    have right := two.leaf
    rw [← same.pc] at right
    apply Crypto.BlsFpNeg.X86_64.Standard.ActualRules.entry_public one.leaf right la lb _ pa
    exact ⟨by rw [pa, pb, same.pc], by rw [ia, ib, frame], by rw [oa, ob, same.dst],
      by rw [sa, sb, stack, stack, same.sp]⟩
  rw [Events.all, Events.all, setup, jump, leaf]

theorem public_trace {s t : Cpu} {a b : Authority} {x y : Trace}
    (bs : Boundary adx s) (bt : Boundary adx t) (same : SamePublic s t)
    (one : Route adx s a x) (two : Route adx t b y) : x.events = y.events := by
  obtain ⟨low, high, pc⟩ := stages adx s bs
  obtain ⟨low', high', pc'⟩ := stages adx t bt
  have first : x.prologue = y.prologue := by
    rw [Replay.observation one.first (by decide +kernel), Replay.observation two.first (by decide +kernel)]
    exact enter_public same.pc same.sp bs.live bt.live
  have tail : x.epilogue = y.epilogue := by
    rw [Replay.observation one.last (by decide +kernel), Replay.observation two.last (by decide +kernel)]
    exact caller_return_public 56#64 4 (by rw [pc, pc', same.pc])
      (by rw [(body adx s bs).stack, (body adx t bt).stack, temporary, temporary, same.sp])
      (body adx s bs).live (body adx t bt).live
  rw [Trace.events, Trace.events, first, public_segment bs bt same low low' one.low two.low,
    public_segment bs bt same high high' one.high two.high, tail]

end Crypto.BlsFp2NegLegacy.X86_64
