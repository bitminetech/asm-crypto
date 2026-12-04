import Proofs.BlsFp6MulV.X86Path
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.BlsFp6MulV.X86_64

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

private def entrySetup : List Instr := keepPointers ++
  [⟨.lea .q .rdi (fromReg .rsp 0), 4⟩, ⟨.lea .q .rsi (fromReg .rbp 192), 7⟩]

private theorem entrySetup_events (u : Cpu) (live : u.ms = none) :
    observations entrySetup u =
      [(u.rip, move .rbx .rdi, []), (u.rip+3#64, move .rbp .rsi, []),
       (u.rip+6#64, ⟨.lea .q .rdi (fromReg .rsp 0), 4⟩, []),
       (u.rip+10#64, ⟨.lea .q .rsi (fromReg .rbp 192), 7⟩, [])] := by
  change observations ([move .rbx .rdi, move .rbp .rsi] ++ _) u = _
  simp only [List.cons_append, List.nil_append, observations]
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live),
    lea_reg _ .rdi .rsp 0 4 (by exact live)]
  simp only [BitVec.add_assoc]
  rfl

private theorem prepare_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    observations prepare s = observations prepare t := by
  change observations (callerEnter 104#64 4 ++ entrySetup) s = observations (callerEnter 104#64 4 ++ entrySetup) t
  rw [observations_append, observations_append, caller_enter_public 104#64 4 pc sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  rw [entrySetup_events _ ((entered_caller_state s 104#64 4).1.trans ls),
    entrySetup_events _ ((entered_caller_state t 104#64 4).1.trans lt),
    (entered_caller_state s 104#64 4).2.1, (entered_caller_state t 104#64 4).2.1, pc]

private theorem setup_public (kind : Phase) {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations kind.setup s = observations kind.setup t := by
  cases kind <;>
    simp (config := {decide := true}) [Phase.setup, highArgs, middleArgs, lowArgs, observations,
      ctrAccesses, lea_reg, ls, lt, pc, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

private theorem phase_public (kind : Phase) {s t : Cpu} (pc : s.rip = t.rip)
    (source : kind.source s = kind.source t) (target : kind.target s = kind.target t)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (kind.setup ++ copy) s = observations (kind.setup ++ copy) t := by
  have shape : copy.all wrapperShape = true := by decide +kernel
  rw [observations_append, observations_append, setup_public kind pc liveS liveT, copy_observations shape,
    copy_observations shape, phase_copy_events kind s liveS, phase_copy_events kind t liveT, pc, source, target]

abbrev SamePublic := Crypto.BlsFp2MulNr.X86_64.SamePublic

private theorem callee_public {s t : Cpu} (same : SamePublic s t) (p : Prepared s (arguments s)) (q : Prepared t (arguments t)) :
    Crypto.BlsFp2MulNr.X86_64.SamePublic (child s) (child t) := by
  have frame : temporary s = temporary t := congrArg (· - 152#64) same.sp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change callee s.rip = callee t.rip; rw [same.pc]
  · simp only [child, entered, Regs.get_set_same, p.rsp, q.rsp, frame]
  · exact (called_register s .rdi (by decide)).trans (p.target.trans (frame.trans
      ((called_register t .rdi (by decide)).trans q.target).symm))
  · exact (called_register s .rsi (by decide)).trans (p.source.trans ((congrArg (· + 192#64) same.src).trans
      ((called_register t .rsi (by decide)).trans q.source).symm))
  · change (child s).mem.readSize .q ((child s).regs.get .rsp) =
      (child t).mem.readSize .q ((child t).regs.get .rsp)
    rw [called_return s, called_return t, same.pc]

set_option maxHeartbeats 6000000 in
theorem public_trace {s t : Cpu} {a b : Authority} {x y : Trace}
    (left : Route s a x) (right : Route t b y) (bs : Boundary s) (bt : Boundary t) (same : SamePublic s t) :
    x.events s = y.events t := by
  have p := prepared s bs.live
  have q := prepared t bt.live
  have sourceEq : input s = input t := same.src
  have targetEq : output s = output t := same.dst
  have frame : temporary s = temporary t := congrArg (· - 152#64) same.sp
  have first : x.entry = y.entry := by
    rw [Replay.observation left.entry fragments.1.2, Replay.observation right.entry fragments.1.2]
    exact prepare_public same.pc same.sp bs.live bt.live
  have branch : callEvent .wrapper (arguments s) = callEvent .wrapper (arguments t) := by
    simp only [callEvent, p.pc, q.pc, same.pc, p.rsp, q.rsp, frame]
  have inner := Crypto.BlsFp2MulNr.X86_64.public_trace left.child.route right.child.route
    (nested_boundary s bs p) (nested_boundary t bt q) (callee_public same p q)
  have c := left.child
  have d := right.child
  have l := left.rotation
  have r := right.rotation
  have highPC : (afterChild s).rip = (afterChild t).rip := by rw [c.returns, d.returns, same.pc]
  have high : x.high = y.high := by
    rw [Replay.observation left.high (phase_cert .high).2, Replay.observation right.high (phase_cert .high).2]
    apply phase_public .high highPC _ _ c.live d.live
    · change (afterChild s).regs.get .rbp + 96#64 = (afterChild t).regs.get .rbp + 96#64
      rw [c.src, d.src, sourceEq]
    · change (afterChild s).regs.get .rbx + 192#64 = (afterChild t).regs.get .rbx + 192#64
      rw [c.dst, d.dst, targetEq]
  have midPC : (afterHigh s).rip = (afterHigh t).rip := by rw [l.high.pc, r.high.pc, highPC]
  have mid : x.middle = y.middle := by
    rw [Replay.observation left.middle (phase_cert .middle).2, Replay.observation right.middle (phase_cert .middle).2]
    apply phase_public .middle midPC _ _ l.high.live r.high.live
    · change (afterHigh s).regs.get .rbp + 0#64 = (afterHigh t).regs.get .rbp + 0#64
      rw [l.high.savedSrc, r.high.savedSrc, c.src, d.src, sourceEq]
    · change (afterHigh s).regs.get .rbx + 96#64 = (afterHigh t).regs.get .rbx + 96#64
      rw [l.high.savedDst, r.high.savedDst, c.dst, d.dst, targetEq]
  have lowPC : (afterMiddle s).rip = (afterMiddle t).rip := by rw [l.middle.pc, r.middle.pc, midPC]
  have low : x.low = y.low := by
    rw [Replay.observation left.low (phase_cert .low).2, Replay.observation right.low (phase_cert .low).2]
    apply phase_public .low lowPC _ _ l.middle.live r.middle.live
    · change (afterMiddle s).regs.get .rsp + 0#64 = (afterMiddle t).regs.get .rsp + 0#64
      rw [l.middle.stack, r.middle.stack, l.high.stack, r.high.stack, c.stack, d.stack, frame]
    · change (afterMiddle s).regs.get .rbx + 0#64 = (afterMiddle t).regs.get .rbx + 0#64
      rw [l.middle.savedDst, r.middle.savedDst, l.high.savedDst, r.high.savedDst, c.dst, d.dst, targetEq]
  have finish : x.finish = y.finish := by
    rw [Replay.observation left.finish fragments.2.2, Replay.observation right.finish fragments.2.2]
    exact caller_return_public 104#64 4 (by rw [l.cursor, r.cursor, same.pc]) (by rw [l.stack, r.stack, frame]) l.live r.live
  simp only [Trace.events, first, branch, inner, high, mid, low, finish]

end Crypto.BlsFp6MulV.X86_64
