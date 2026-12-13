import Proofs.BlsG2Affine.X86Entry
import Proofs.BlsFp2Inverse.X86WrapperPublic

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_append caller_enter_public)
open Crypto.Poly1305.X86_64 (caller_enter_execution enteredCaller entered_caller_state)
open Crypto.BlsFpMul.X86_64 (mov)

theorem observed {s t : Cpu} {base : Val} {a : Authority} {ops : List Instr} {events : List Event}
    (run : Replay decoder x86Instructions base a s ops events t)
    (shapes : ops.all wrapperShape = true) : events = observations ops s := by
  induction run with
  | nil => rfl
  | @step s out i code events data _ _ form seen _ more ih =>
    simp only [List.all_cons, Bool.and_eq_true] at shapes
    have same : Crypto.AES128CTR.X86_64.ctrAccesses s i = Crypto.BlsFpNeg.X86_64.localAccesses s i := by
      have scalar : Crypto.X86_64.ScalarLeaf i := by
        cases form with
        | scalar proof => exact proof
        | negate same => simp [same, wrapperShape] at shapes
      rw [Crypto.AES128CTR.X86_64.ctr_scalar_accesses scalar]
      rcases i with ⟨op, width⟩
      obtain ⟨known, same⟩ := scalar
      change op = known.op at same
      subst op
      cases known <;> try rfl
      case count => simp only [Crypto.X86_64.ScalarForm.op]; split <;> rfl
    simp only [observations, same, seen, Option.getD_some, ih shapes.2]

private theorem move_events (s : Cpu) (live : s.ms = none) :
    observations [mov .rbx .rsi, mov .rbp .rdi] s =
      [(s.rip, mov .rbx .rsi, []), (s.rip + 3#64, mov .rbp .rdi, [])] := by
  simp only [observations, mov]
  rw [Crypto.HMACSHA256.X86_64.move_reg s .rbx .rsi 3 live]
  rfl

theorem enter_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) : observations enter s = observations enter t := by
  have one := entered_caller_state s 296#64 7
  have two := entered_caller_state t 296#64 7
  have samePC : (enteredCaller s 296#64 7).rip = (enteredCaller t 296#64 7).rip := by
    rw [one.2.1, two.2.1, pc]
  rw [enter, observations_append, observations_append, caller_enter_public 296#64 7 pc sp liveS liveT,
    caller_enter_execution _ _ _ liveS, caller_enter_execution _ _ _ liveT]
  rw [move_events _ (one.1.trans liveS), move_events _ (two.1.trans liveT), samePC]

private theorem address_observed (reg : GPR) (op : Operand) (s : Cpu) (tail : List Instr) :
    observations (operandInstruction reg op :: tail) s =
      (s.rip, operandInstruction reg op, []) :: observations tail (step (operandInstruction reg op) s) := by
  rfl

private theorem codes_public (args : List (GPR × Operand)) {s t : Cpu}
    (pc : s.rip = t.rip) (sl : s.ms = none) (tl : t.ms = none) :
    observations (args.map fun (r, op) => operandInstruction r op) s =
      observations (args.map fun (r, op) => operandInstruction r op) t := by
  induction args generalizing s t with
  | nil => rfl
  | cons arg rest ih =>
    obtain ⟨reg, op⟩ := arg
    simp only [List.map_cons, address_observed]
    rw [address_effect _ _ _ sl, address_effect _ _ _ tl, pc]
    exact congrArg (_ :: ·) (ih (congrArg (· + BitVec.ofNat 64 (operandInstruction reg op).len) pc) sl tl)

theorem args_public (site : Site) {s t : Cpu} (pc : s.rip = t.rip)
    (sl : s.ms = none) (tl : t.ms = none) :
    observations (arguments site) s = observations (arguments site) t :=
  codes_public _ pc sl tl

theorem Dispatch.public_trace {base : Val} {c d : Invocation base} {s t : Cpu} {site : Site} {off : Nat}
    {events other : List Event} (x : Dispatch c s site off events) (y : Dispatch d t site off other)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (sl : s.ms = none) (tl : t.ms = none) : events = other := by
  obtain ⟨e, a, ea⟩ := x.trace
  obtain ⟨f, b, fb⟩ := y.trace
  have forms : (arguments site).all wrapperShape = true := args_form site
  have q := prepared site s sl
  have r := prepared site t tl
  rw [ea, fb, observed a forms, observed b forms, args_public site pc sl tl]
  simp only [callEvent, q.pc, r.pc, q.stack, r.stack, pc, sp]

theorem Dispatch.event_count {base : Val} {c : Invocation base} {s : Cpu} {site : Site} {off : Nat}
    {events : List Event} (x : Dispatch c s site off events) :
    events.length = (arguments site).length + 1 := by
  obtain ⟨e, a, ea⟩ := x.trace
  rw [ea, List.length_append, List.length_singleton, a.event_count]

end Crypto.BlsG2Affine.X86_64
