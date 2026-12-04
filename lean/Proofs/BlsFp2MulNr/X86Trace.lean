import Proofs.BlsFp2MulNr.X86Path
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.BlsFp2MulNr.X86_64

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

private def setup : List Instr := keepPointers ++
  [⟨.lea .q .rdi (fromReg .rsp 0), 4⟩, ⟨.lea .q .rsi (fromReg .rbp 0), 4⟩,
   ⟨.lea .q .rdx (fromReg .rbp 48), 4⟩]

private theorem setup_events (u : Cpu) (live : u.ms = none) :
    observations setup u =
      [(u.rip, move .rbx .rdi, []), (u.rip+3#64, move .rbp .rsi, []),
       (u.rip+6#64, ⟨.lea .q .rdi (fromReg .rsp 0), 4⟩, []),
       (u.rip+10#64, ⟨.lea .q .rsi (fromReg .rbp 0), 4⟩, []),
       (u.rip+14#64, ⟨.lea .q .rdx (fromReg .rbp 48), 4⟩, [])] := by
  change observations ([move .rbx .rdi, move .rbp .rsi] ++ _) u = _
  simp only [List.cons_append, List.nil_append, observations]
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live),
    lea_reg _ .rdi .rsp 0 4 (by exact live), lea_reg _ .rsi .rbp 0 4 (by exact live)]
  simp only [BitVec.add_assoc]
  rfl

private theorem prepare_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    observations beforeSub s = observations beforeSub t := by
  change observations (callerEnter 56#64 4 ++ setup) s = observations (callerEnter 56#64 4 ++ setup) t
  rw [observations_append, observations_append, caller_enter_public 56#64 4 pc sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  rw [setup_events _ ((entered_caller_state s 56#64 4).1.trans ls),
    setup_events _ ((entered_caller_state t 56#64 4).1.trans lt),
    (entered_caller_state s 56#64 4).2.1, (entered_caller_state t 56#64 4).2.1, pc]

private theorem args_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations beforeAdd s = observations beforeAdd t := by
  simp (config := {decide := true}) [beforeAdd, observations, ctrAccesses, lea_reg, ls, lt, pc,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

private theorem copy_start_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations copyStart s = observations copyStart t := by
  simp (config := {decide := true}) [copyStart, observations, ctrAccesses, lea_reg, ls, lt, pc,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  dst : output s = output t
  src : input s = input t
  link : s.mem.readSize .q (outerLink s).base = t.mem.readSize .q (outerLink t).base

private theorem sub_public {s t : Cpu} (same : SamePublic s t) (p : Prepared s (subArgs s))
    (q : Prepared t (subArgs t)) : Crypto.BlsFpSub.X86_64.SameAddress (subEntry s) (subEntry t) 0 := by
  have temp : temporary s = temporary t := congrArg (· - 104#64) same.sp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change CallSite.callee .difference s.rip = CallSite.callee .difference t.rip; rw [same.pc]
  · intro _
    constructor
    · exact (called_register .difference s.rip _ .rsi (by decide)).trans (p.left.trans
        (same.src.trans ((called_register .difference t.rip _ .rsi (by decide)).trans q.left).symm))
    · exact (called_register .difference s.rip _ .rdx (by decide)).trans (p.right.trans
        ((congrArg (· + 48#64) same.src).trans ((called_register .difference t.rip _ .rdx (by decide)).trans q.right).symm))
  · exact (called_register .difference s.rip _ .rdi (by decide)).trans (p.target.trans
      (temp.trans ((called_register .difference t.rip _ .rdi (by decide)).trans q.target).symm))
  · change ((CallSite.difference.entered s.rip (subArgs s)).regs.get .rsp) =
      (CallSite.difference.entered t.rip (subArgs t)).regs.get .rsp
    simp only [CallSite.entered, Regs.get_set_same, p.rsp, q.rsp, temp]

private theorem add_public {s t : Cpu} (same : SamePublic s t) (f : Subtracted s)
    (g : Subtracted t) : Crypto.BlsFpAdd.X86_64.SameAddress (addEntry s) (addEntry t) 0 := by
  have p : SumArgs (afterSub s) (addArgs s) := sum_args _ f.live
  have q : SumArgs (afterSub t) (addArgs t) := sum_args _ g.live
  have temp : temporary s = temporary t := congrArg (· - 104#64) same.sp
  have src : (afterSub s).regs.get .rbp = (afterSub t).regs.get .rbp := by rw [f.savedSrc, g.savedSrc, same.src]
  have dst : (afterSub s).regs.get .rbx = (afterSub t).regs.get .rbx := by rw [f.savedDst, g.savedDst, same.dst]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change CallSite.callee .sum s.rip = CallSite.callee .sum t.rip; rw [same.pc]
  · intro _
    constructor
    · exact (called_register .sum s.rip _ .rsi (by decide)).trans (p.left.trans
        (src.trans ((called_register .sum t.rip _ .rsi (by decide)).trans q.left).symm))
    · exact (called_register .sum s.rip _ .rdx (by decide)).trans (p.right.trans
        ((congrArg (· + 48#64) src).trans ((called_register .sum t.rip _ .rdx (by decide)).trans q.right).symm))
  · exact (called_register .sum s.rip _ .rdi (by decide)).trans (p.target.trans
      ((congrArg (· + 48#64) dst).trans ((called_register .sum t.rip _ .rdi (by decide)).trans q.target).symm))
  · change ((CallSite.sum.entered s.rip (addArgs s)).regs.get .rsp) =
      (CallSite.sum.entered t.rip (addArgs t)).regs.get .rsp
    simp only [CallSite.entered, Regs.get_set_same, p.rsp, q.rsp, f.rsp, g.rsp, temp]

set_option maxHeartbeats 6000000 in
theorem public_trace {s t : Cpu} {a b : Authority} {x y : Trace}
    (one : Route s a x) (two : Route t b y) (bs : Boundary s) (bt : Boundary t) (same : SamePublic s t) :
    x.events = y.events := by
  have ps : Prepared s (subArgs s) := prepared s bs.live
  have pt : Prepared t (subArgs t) := prepared t bt.live
  have fs := subtract_effect s bs
  have ft := subtract_effect t bt
  have gs := add_effect s bs fs
  have gt := add_effect t bt ft
  have cs := ready_copy s gs
  have ct := ready_copy t gt
  have ws := copy_effect s bs cs
  have wt := copy_effect t bt ct
  have as₁ : SumArgs (afterSub s) (addArgs s) := sum_args _ fs.live
  have as₂ : SumArgs (afterSub t) (addArgs t) := sum_args _ ft.live
  have frame : temporary s = temporary t := congrArg (· - 104#64) same.sp
  have start : x.prologue = y.prologue := by
    rw [Replay.observation one.prologue fragments.1.2, Replay.observation two.prologue fragments.1.2]
    exact prepare_public same.pc same.sp bs.live bt.live
  have here₁ : x.jump₁ = y.jump₁ := by
    simp only [one.jump₁, two.jump₁, callEvent, ps.pc, pt.pc, ps.rsp, pt.rsp, same.pc, frame]
  have sub : x.subtract = y.subtract := by
    have addr : Image.subtract.address s = Image.subtract.address t := congrArg (CallSite.callee .difference) same.pc
    have right := two.subtract
    rw [← addr] at right
    exact Crypto.BlsFpSub.X86_64.public_trace one.subtract right (sub_public same ps pt) rfl
  have args : x.args = y.args := by
    rw [Replay.observation one.args fragments.2.1.2, Replay.observation two.args fragments.2.1.2]
    exact args_public (by rw [fs.pc, ft.pc, same.pc]) fs.live ft.live
  have here₂ : x.jump₂ = y.jump₂ := by
    simp only [one.jump₂, two.jump₂, callEvent, as₁.pc, as₂.pc, fs.pc, ft.pc, as₁.rsp, as₂.rsp, fs.rsp, ft.rsp, same.pc, frame]
  have add : x.addition = y.addition := by
    have addr : Image.addition.address s = Image.addition.address t := congrArg (CallSite.callee .sum) same.pc
    have right := two.addition
    rw [← addr] at right
    exact Crypto.BlsFpAdd.X86_64.public_trace one.addition right (add_public same fs ft) rfl
  have setupObs : x.setup = y.setup := by
    rw [Replay.observation one.setup fragments.2.2.1.2, Replay.observation two.setup fragments.2.2.1.2]
    exact copy_start_public (by rw [gs.pc, gt.pc, same.pc]) gs.live gt.live
  have copied : x.copied = y.copied := by
    have observations_copy (u : Cpu) (live : u.ms = none) : observations copy u =
        Crypto.BlsG1Neg.X86_64.copyEventsSeries u.rip (src u) (dst u) 6 :=
      (copy_observations fragments.2.2.2.1.2).trans (Crypto.BlsG1Neg.X86_64.copy_sequence_events 6 u live)
    rw [Replay.observation one.copied fragments.2.2.2.1.2, Replay.observation two.copied fragments.2.2.2.1.2,
      observations_copy _ cs.live, observations_copy _ ct.live, cs.cursor, ct.cursor, cs.source, ct.source,
      cs.target, ct.target, same.pc, frame, same.dst]
  have finish : x.epilogue = y.epilogue := by
    rw [Replay.observation one.epilogue fragments.2.2.2.2.2, Replay.observation two.epilogue fragments.2.2.2.2.2]
    exact caller_return_public 56#64 4 (by rw [ws.cursor, wt.cursor, same.pc])
      (by rw [ws.stack, wt.stack, frame]) ws.live wt.live
  simp only [Trace.events, start, here₁, sub, args, here₂, add, setupObs, copied, finish]

end Crypto.BlsFp2MulNr.X86_64
