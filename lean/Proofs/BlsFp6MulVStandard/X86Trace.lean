import Proofs.BlsFp6MulVStandard.X86Path
import Proofs.BlsFp2MulNrStandard.X86Trace
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.BlsFp6MulVStandard.X86_64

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

open Crypto.BlsFp6MulV.X86_64 (highArgs middleArgs lowArgs)

private def wrapperShape (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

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

private def entrySetup : List Instr := [move .rbx .rsi, move .rbp .rdi,
  ⟨.lea .q .rdi (fromReg .rbp 192), 7⟩, ⟨.lea .q .rsi (fromReg .rsp 0), 4⟩]

private theorem entrySetup_events (u : Cpu) (live : u.ms = none) :
    observations entrySetup u =
      [(u.rip, move .rbx .rsi, []), (u.rip+3#64, move .rbp .rdi, []),
       (u.rip+6#64, ⟨.lea .q .rdi (fromReg .rbp 192), 7⟩, []),
       (u.rip+13#64, ⟨.lea .q .rsi (fromReg .rsp 0), 4⟩, [])] := by
  simp only [entrySetup, observations]
  rw [move_effect _ .rbx .rsi live, move_effect _ .rbp .rdi (by exact live),
    lea_reg _ .rdi .rbp 192 7 (by exact live)]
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

open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.BlsG1Neg.X86_64 (address)

private def copyEvents (pc src dst : Val) : List Event :=
  [(pc, loadWord .r8 .rcx 0 3, [⟨false, src, 8⟩]),
   (pc + 3#64, saveWord .rdx 0 .r8 3, [⟨true, dst, 8⟩]),
   (pc + 6#64, address .rcx .rcx 8 4, []),
   (pc + 10#64, address .rdx .rdx 8 4, [])]

private theorem single_copy_events (s : Cpu) (live : s.ms = none) :
    Crypto.BlsG1Neg.X86_64.observations copyWord s = copyEvents s.rip (src s) (dst s) := by
  simp only [copyWord, Crypto.BlsG1Neg.X86_64.observations]
  rw [step_mov_reg_mem .q .r8 _ live rfl, step_mov_mem_reg .q _ .r8 (by exact live) rfl,
    lea_reg _ .rcx .rcx 8 4 (by exact live)]
  simp (config := {decide := true}) [copyEvents, Regs.get_set_ne, loadWord, saveWord, address, src, dst,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, BitVec.add_assoc]

private def copyEventsSeries (pc src dst : Val) : Nat → List Event
  | 0 => []
  | n + 1 => copyEvents pc src dst ++ copyEventsSeries (pc + 14#64) (src + 8#64) (dst + 8#64) n

private theorem copies_events (n : Nat) (s : Cpu) (live : s.ms = none) :
    Crypto.BlsG1Neg.X86_64.observations (List.replicate n copyWord).flatten s =
      copyEventsSeries s.rip (src s) (dst s) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_, source, target, pc, still, _, _, _, _⟩ := copy_word_with_status s live
    rw [show (List.replicate (n+1) copyWord).flatten = copyWord ++ (List.replicate n copyWord).flatten by
      simp [List.replicate_succ], Crypto.BlsG1Neg.X86_64.observations_append, single_copy_events _ live]
    change _ ++ Crypto.BlsG1Neg.X86_64.observations (List.replicate n copyWord).flatten (execute copyWord s) = _
    rw [ih _ still]
    change _ ++ copyEventsSeries _ ((execute copyWord s).regs.get .rcx) ((execute copyWord s).regs.get .rdx) n = _
    rw [pc, source, target]
    rfl

private theorem phase_copy_events (kind : Phase) (s : Cpu) (live : s.ms = none) :
    Crypto.BlsG1Neg.X86_64.observations copy (execute kind.setup s) =
      copyEventsSeries (s.rip + BitVec.ofNat 64 kind.bytes) (kind.source s) (kind.target s) 12 := by
  have a := setup_effect kind s live
  rw [copy, copies_events _ _ a.live, a.cursor, a.source, a.target]

private theorem phase_public (kind : Phase) {s t : Cpu} (pc : s.rip = t.rip)
    (source : kind.source s = kind.source t) (target : kind.target s = kind.target t)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (kind.setup ++ copy) s = observations (kind.setup ++ copy) t := by
  have shape : copy.all wrapperShape = true := by decide +kernel
  rw [observations_append, observations_append, setup_public kind pc liveS liveT, copy_observations shape,
    copy_observations shape, phase_copy_events kind s liveS, phase_copy_events kind t liveT, pc, source, target]

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  src : input s = input t
  dst : output s = output t
  link : s.mem.readSize .q (outerLink s).base = t.mem.readSize .q (outerLink t).base

private theorem callee_public (sha : Bool) {s t : Cpu} (same : SamePublic s t)
    (p : Prepared s (arguments s)) (q : Prepared t (arguments t)) :
    Crypto.BlsFp2MulNrStandard.X86_64.SamePublic (child sha s) (child sha t) := by
  have frame : temporary s = temporary t := congrArg (· - 152#64) same.sp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [child, entered, Regs.get_set_same, p.rsp, q.rsp, frame]
  · exact (called_register sha s .rdi (by decide)).trans (p.source.trans ((congrArg (· + 192#64) same.src).trans
      ((called_register sha t .rdi (by decide)).trans q.source).symm))
  · exact (called_register sha s .rsi (by decide)).trans (p.target.trans (frame.trans
      ((called_register sha t .rsi (by decide)).trans q.target).symm))
  · change (child sha s).mem.readSize .q ((child sha s).regs.get .rsp) =
      (child sha t).mem.readSize .q ((child sha t).regs.get .rsp)
    rw [called_return sha s, called_return sha t, same.pc]

private theorem pair_children {sha : Bool} {a b : Val}
    {c : Crypto.BlsFp2MulNrStandard.X86_64.Call sha a} {d : Crypto.BlsFp2MulNrStandard.X86_64.Call sha b}
    (base : a = b) {h l m u e h' l' m' u' e'}
    (r : Crypto.BlsFp2MulNrStandard.X86_64.Run c h l m u e)
    (t : Crypto.BlsFp2MulNrStandard.X86_64.Run d h' l' m' u' e')
    (same : Crypto.BlsFp2MulNrStandard.X86_64.SamePublic c.cpu d.cpu) :
    Crypto.BlsFp2MulNrStandard.X86_64.events c h l m u e = Crypto.BlsFp2MulNrStandard.X86_64.events d h' l' m' u' e' := by
  subst b
  exact Crypto.BlsFp2MulNrStandard.X86_64.paired r t same

set_option maxHeartbeats 6000000 in
theorem public_trace {sha : Bool} {base : Val} {a b : Call sha base} {x y : Trace}
    (left : Route a x) (right : Route b y) (same : SamePublic a.cpu b.cpu) :
    x.events sha a.cpu = y.events sha b.cpu := by
  let s := a.cpu
  let t := b.cpu
  have bs := a.boundary
  have bt := b.boundary
  have p := prepared s bs.live
  have q := prepared t bt.live
  have sourceEq : input s = input t := same.src
  have targetEq : output s = output t := same.dst
  have frame : temporary s = temporary t := congrArg (· - 152#64) same.sp
  have first : x.entry = y.entry := by
    rw [Replay.observation left.entry (by decide +kernel), Replay.observation right.entry (by decide +kernel)]
    exact prepare_public same.pc same.sp bs.live bt.live
  have branchEq : callEvent sha (arguments a.cpu) = callEvent sha (arguments b.cpu) := by
    have samePC : s.rip = t.rip := same.pc
    change callEvent sha (arguments s) = callEvent sha (arguments t)
    simp only [callEvent, p.pc, q.pc, samePC, p.rsp, q.rsp, frame]
  obtain ⟨_, _, _, _, _, r, rflEq⟩ := left.nested
  obtain ⟨_, _, _, _, _, q', rflEq'⟩ := right.nested
  have inner : x.child = y.child := rflEq.trans ((pair_children (congrArg (callee sha) same.pc)
    r q' (callee_public sha same p q)).trans rflEq'.symm)
  have c := left.child
  have d := right.child
  have l := left.rotation
  have r := right.rotation
  have highPC : (afterChild sha s).rip = (afterChild sha t).rip := by rw [c.returns, d.returns, same.pc]
  have high : x.high = y.high := by
    rw [Replay.observation left.high (by decide +kernel), Replay.observation right.high (by decide +kernel)]
    apply phase_public .high highPC _ _ c.live d.live
    · change (afterChild sha s).regs.get .rbp + 96#64 = (afterChild sha t).regs.get .rbp + 96#64
      rw [c.src, d.src, sourceEq]
    · change (afterChild sha s).regs.get .rbx + 192#64 = (afterChild sha t).regs.get .rbx + 192#64
      rw [c.dst, d.dst, targetEq]
  have midPC : (afterHigh (afterChild sha s)).rip = (afterHigh (afterChild sha t)).rip := by rw [l.high.pc, r.high.pc, highPC]
  have mid : x.middle = y.middle := by
    rw [Replay.observation left.middle (by decide +kernel), Replay.observation right.middle (by decide +kernel)]
    apply phase_public .middle midPC _ _ l.high.live r.high.live
    · change (afterHigh (afterChild sha s)).regs.get .rbp + 0#64 = (afterHigh (afterChild sha t)).regs.get .rbp + 0#64
      rw [l.high.savedSrc, r.high.savedSrc, c.src, d.src, sourceEq]
    · change (afterHigh (afterChild sha s)).regs.get .rbx + 96#64 = (afterHigh (afterChild sha t)).regs.get .rbx + 96#64
      rw [l.high.savedDst, r.high.savedDst, c.dst, d.dst, targetEq]
  have lowPC : (afterMiddle (afterChild sha s)).rip = (afterMiddle (afterChild sha t)).rip := by rw [l.middle.pc, r.middle.pc, midPC]
  have low : x.low = y.low := by
    rw [Replay.observation left.low (by decide +kernel), Replay.observation right.low (by decide +kernel)]
    apply phase_public .low lowPC _ _ l.middle.live r.middle.live
    · change (afterMiddle (afterChild sha s)).regs.get .rsp + 0#64 = (afterMiddle (afterChild sha t)).regs.get .rsp + 0#64
      rw [l.middle.stack, r.middle.stack, l.high.stack, r.high.stack, c.stack, d.stack, frame]
    · change (afterMiddle (afterChild sha s)).regs.get .rbx + 0#64 = (afterMiddle (afterChild sha t)).regs.get .rbx + 0#64
      rw [l.middle.savedDst, r.middle.savedDst, l.high.savedDst, r.high.savedDst, c.dst, d.dst, targetEq]
  have finish : x.finish = y.finish := by
    rw [Replay.observation left.finish (by decide +kernel), Replay.observation right.finish (by decide +kernel)]
    exact caller_return_public 104#64 4 (by rw [l.cursor, r.cursor, same.pc]) (by rw [l.stack, r.stack, frame]) l.live r.live
  simp only [Trace.events, first, branchEq, inner, high, mid, low, finish]

end Crypto.BlsFp6MulVStandard.X86_64
