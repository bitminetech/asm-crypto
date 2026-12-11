import Proofs.BlsFp12Conjugate.X86Path
import Proofs.BlsFp6NegStandard.X86Trace
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.BlsFp12Conjugate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses
  caller_enter_public caller_return_public)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp2NegStandard.X86_64 (keepPointers move move_effect lea_reg)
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

private theorem prepare_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    observations prepare s = observations prepare t := by
  let ops : List Instr := [move .rbx .rsi, move .rbp .rdi,
    ⟨.lea .q .rcx (fromReg .rbp 0), 4⟩, ⟨.lea .q .rdx (fromReg .rbx 0), 3⟩]
  change observations (callerEnter 8#64 4 ++ ops) s = observations (callerEnter 8#64 4 ++ ops) t
  rw [observations_append, observations_append, caller_enter_public 8#64 4 pc sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have quiet {u v : Cpu} (same : u.rip = v.rip) (left : u.ms = none) (right : v.ms = none) :
      observations ops u = observations ops v := by
    have publicPrefix (w : Cpu) (live : w.ms = none) :
        observations ops w =
          [(w.rip, move .rbx .rsi, []), (w.rip + 3#64, move .rbp .rdi, []),
           (w.rip + 6#64, ⟨.lea .q .rcx (fromReg .rbp 0), 4⟩, []),
           (w.rip + 10#64, ⟨.lea .q .rdx (fromReg .rbx 0), 3⟩, [])] := by
      simp only [ops, observations]
      rw [move_effect _ .rbx .rsi live, move_effect _ .rbp .rdi (by exact live),
        lea_reg _ .rcx .rbp 0 4 (by exact live)]
      simp only [BitVec.add_assoc]
      rfl
    rw [publicPrefix u left, publicPrefix v right, same]
  have tail := quiet (by rw [(entered_caller_state s 8#64 4).2.1,
    (entered_caller_state t 8#64 4).2.1, pc])
    ((entered_caller_state s 8#64 4).1.trans ls) ((entered_caller_state t 8#64 4).1.trans lt)
  exact congrArg (observations (callerEnter 8#64 4) t ++ ·) tail

private theorem args_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations highArgs s = observations highArgs t := by
  simp (config := {decide := true}) [highArgs, observations, ctrAccesses, lea_reg, ls, lt, pc,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  dst : output s = output t
  src : input s = input t
  link : s.mem.readSize .q (outerLink s).base = t.mem.readSize .q (outerLink t).base

set_option maxRecDepth 18000 in
private theorem prefix_public {s t : Cpu} (bs : Boundary s) (bt : Boundary t) (same : SamePublic s t) :
    observations beforeCall s = observations beforeCall t := by
  open Crypto.BlsG1Neg.X86_64 (copySequence copy_sequence_events) in
  have copied : ∀ u, (u.ms = none) → observations copy u =
      Crypto.BlsG1Neg.X86_64.copyEventsSeries u.rip (src u) (dst u) 36 :=
    fun u live => (copy_observations (by decide +kernel)).trans (copy_sequence_events 36 u live)
  let u := execute prepare s
  let v := execute prepare t
  have p : Entry s u := entry s bs.live
  have q : Entry t v := entry t bt.live
  have one : Copied u (execute copy u) 36 := copy_prefix u p.live (p.target ▸ low_valid bs.outputValid) (p.source ▸ low_valid bs.sourceValid)
    (by rw [p.target, p.source]; exact (Or.inr bs.separate).imp_right (fun sep addr both =>
      sep addr ⟨held_low both.1, held_low both.2⟩)) 36 (by decide)
  have two : Copied v (execute copy v) 36 := copy_prefix v q.live (q.target ▸ low_valid bt.outputValid) (q.source ▸ low_valid bt.sourceValid)
    (by rw [q.target, q.source]; exact (Or.inr bt.separate).imp_right (fun sep addr both =>
      sep addr ⟨held_low both.1, held_low both.2⟩)) 36 (by decide)
  simp only [beforeCall, observations_append, execute_append]
  change (observations prepare s ++ observations copy u) ++ observations highArgs (execute copy u) =
    (observations prepare t ++ observations copy v) ++ observations highArgs (execute copy v)
  rw [prepare_public same.pc same.sp bs.live bt.live, copied u p.live, copied v q.live,
    p.pc, q.pc, p.source, q.source, p.target, q.target, same.pc, same.src, same.dst]
  rw [args_public (by rw [one.pc, two.pc, p.pc, q.pc, same.pc]) one.live two.live]

attribute [local irreducible] prepared

private theorem child_public {s t : Cpu} (same : SamePublic s t)
    (hs : Prepared s (prepared s)) (ht : Prepared t (prepared t)) :
    Crypto.BlsFp6NegStandard.X86_64.SamePublic (child s) (child t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change calleeAddr s.rip = calleeAddr t.rip
    rw [same.pc]
  · simp only [child, called, Regs.get_set_same, hs.stack, ht.stack, same.sp]
  · have source (w : Cpu) : output (child w) = output (prepared w) :=
      called_register w.rip (prepared w) .rsi (by decide)
    exact (source s).trans (hs.target.trans ((congrArg highAddress same.dst).trans ((source t).trans ht.target).symm))
  · have source (w : Cpu) : input (child w) = input (prepared w) :=
      called_register w.rip (prepared w) .rdi (by decide)
    exact (source s).trans (hs.source.trans ((congrArg highAddress same.src).trans ((source t).trans ht.source).symm))
  · change (child s).mem.readSize .q ((child s).regs.get .rsp) =
      (child t).mem.readSize .q ((child t).regs.get .rsp)
    unfold child
    rw [called_return, called_return, same.pc]

set_option maxRecDepth 20000 in
theorem public_trace {s t : Cpu} {a b : Authority} {x y : Trace}
    (one : Routes s a x) (two : Routes t b y) (bs : Boundary s) (bt : Boundary t) (same : SamePublic s t) :
    x.events = y.events := by
  have hs := prepared_effect_of s bs
  have ht := prepared_effect_of t bt
  have ls := ready_callee s bs hs
  have lt := ready_callee t bt ht
  have rs := after_neg s ls
  have rt := after_neg t lt
  have start : x.startEvents = y.startEvents := by
    rw [Replay.observation one.start fragments.1.2, Replay.observation two.start fragments.1.2]
    exact prefix_public bs bt same
  have branch : x.branch = y.branch := by
    simp only [one.branch, two.branch, callEvent, hs.pc, ht.pc, hs.stack, ht.stack, same.pc, same.sp]
  have inner := Crypto.BlsFp6NegStandard.X86_64.public_trace one.inner two.inner ls.boundary lt.boundary
    (child_public same hs ht)
  have finish : x.suffix = y.suffix := by
    rw [Replay.observation one.finish fragments.2.2, Replay.observation two.finish fragments.2.2]
    exact caller_return_public 8#64 4 (by rw [after_pc s ls rs, after_pc t lt rt, same.pc])
      (by rw [after_stack s ls rs, after_stack t lt rt, same.sp]) rs.live rt.live
  simp only [Trace.events, start, branch, inner, finish]

end Crypto.BlsFp12Conjugate.X86_64
