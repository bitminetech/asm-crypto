import Proofs.BlsFp2Inverse.X86WrapperFrame
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses ctr_scalar_accesses
  caller_enter_public caller_return_public scalarOperations)
open Crypto.Poly1305.X86_64 (Replay caller_enter_execution callerEnter enteredCaller entered_caller_state)
open Crypto.BlsFp2Neg.X86_64 (lea_reg move move_effect)
open Crypto.HMACSHA256.X86_64 (returnCode)

theorem fragment_observed {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {trace : List Event} (path : Replay (codeBytes fast .wrapper) base authority s ops trace t)
    (forms : scalarOperations ops = true) : trace = observations ops s := by
  induction path with
  | nil => rfl
  | @step s _ i next events accesses _ _ _ seen _ rest ih =>
    simp only [scalarOperations, List.all_cons, Bool.and_eq_true] at forms
    obtain ⟨⟨kind, shape⟩, _⟩ := Option.isSome_iff_exists.mp forms.1
    have scalar : Crypto.X86_64.ScalarLeaf i := ⟨kind, shape⟩
    rw [Crypto.Poly1305.X86_64.scalar_accesses scalar] at seen
    simp only [observations, ctr_scalar_accesses scalar, seen, Option.getD_some, ih forms.2]

theorem enter_scalar : scalarOperations enter = true := by decide +kernel
theorem leave_scalar : scalarOperations leave = true := by decide +kernel
theorem args_scalar (site : Site) : scalarOperations (arguments site) = true := by
  cases site <;> decide +kernel

private theorem move_events (s : Cpu) (live : s.ms = none) :
    observations [move .rbx .rsi, move .rbp .rdi] s =
      [(s.rip, move .rbx .rsi, []), (s.rip + 3#64, move .rbp .rdi, [])] := by
  simp only [observations]
  rw [move_effect _ .rbx .rsi live]
  rfl

theorem enter_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) : observations enter s = observations enter t := by
  have one := entered_caller_state s 104#64 4
  have two := entered_caller_state t 104#64 4
  have samePC : (enteredCaller s 104#64 4).rip = (enteredCaller t 104#64 4).rip := by
    rw [one.2.1, two.2.1, pc]
  rw [enter, observations_append, observations_append, caller_enter_public 104#64 4 pc sp liveS liveT,
    caller_enter_execution _ _ _ liveS, caller_enter_execution _ _ _ liveT]
  change _ ++ observations [move .rbx .rsi, move .rbp .rdi] (enteredCaller s 104#64 4) =
    _ ++ observations [move .rbx .rsi, move .rbp .rdi] (enteredCaller t 104#64 4)
  rw [move_events _ (one.1.trans liveS), move_events _ (two.1.trans liveT), samePC]

private theorem lea_events (s : Cpu) (dst : GPR) (ea : Ea) (n : Nat) (tail : List Instr) :
    observations (⟨.lea .q dst ea, n⟩ :: tail) s =
      (s.rip, ⟨.lea .q dst ea, n⟩, []) :: observations tail (step ⟨.lea .q dst ea, n⟩ s) := rfl

private theorem mov_events (s : Cpu) (dst src : GPR) (tail : List Instr) :
    observations (Crypto.BlsFpMul.X86_64.mov dst src :: tail) s =
      (s.rip, Crypto.BlsFpMul.X86_64.mov dst src, []) ::
        observations tail (step (Crypto.BlsFpMul.X86_64.mov dst src) s) := rfl

set_option maxRecDepth 10000 in
theorem args_public (site : Site) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (arguments site) s = observations (arguments site) t := by
  have mov := move_effect
  change ∀ s d a, s.ms = none → step (Crypto.BlsFpMul.X86_64.mov d a) s =
    {s with regs := s.regs.set d (s.regs.get a), rip := s.rip + 3#64} at mov
  cases site <;> simp only [arguments, Site.arguments, List.zip, List.zipWith, List.map, address,
    lea_events, mov_events, lea_reg, mov, liveS, liveT, pc, observations, if_pos, if_neg]
  all_goals rfl

end Crypto.BlsFp2Inverse.X86_64
