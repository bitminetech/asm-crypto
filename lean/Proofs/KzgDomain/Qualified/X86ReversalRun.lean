import Proofs.KzgDomain.Qualified.X86SecondRun

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.KzgBitReversal.X86_64 (callScope callCode Replay ScheduledExecution local_memory_effect localAccesses_overlay)

def shifted {parent child : BorrowScope} (env : Crypto.X86_64.Environment parent) (start : Nat)
    (protected_subset : ∀ p, child.protected p → parent.protected p)
    (exclusive_subset : ∀ p, child.exclusive p → parent.exclusive p) : Crypto.X86_64.Environment child where
  memory tick s := env.memory (start + tick) s
  event tick s := env.event (start + tick) s
  keeps tick s p h := env.keeps (start + tick) s p (protected_subset p h)
  permitted tick s := (narrow env protected_subset exclusive_subset).permitted (start + tick) s

theorem schedule_frame {bytes : List (Array UInt8)} {entry : Val} {authority : Authority}
    {parent child : BorrowScope} {env : Crypto.X86_64.Environment parent} {start tick : Nat}
    {sub : ∀ p, child.protected p → parent.protected p} {use : ∀ p, child.exclusive p → parent.exclusive p}
    {s out : Cpu} {trace : List Event}
    (path : ScheduledExecution bytes entry authority (shifted env start sub use) tick s trace out)
    (access : ∀ e ∈ trace, CallAccess child (ReportedAccess e.1 e.2.1 e.2.2)) (p : Val) (held : parent.protected p)
    (outside : ¬child.exclusive p) :
    out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step tick before out op tail data live fetched form observed grants later ih =>
    let actual : Cpu := {before with mem := env.memory (start + tick) before}
    have obs := (localAccesses_overlay before actual.mem op).trans observed
    obtain ⟨effect, writes, applied, _⟩ :=
      local_memory_effect op actual actual.mem data form live obs (fun _ _ => rfl)
    have away : ¬effect.touches p := fun hit => outside ((access _ List.mem_cons_self).2.1 p (writes p hit))
    have same : (step op actual).mem.read p = before.mem.read p := by
      rw [applied, effect.frame _ _ away]
      exact env.keeps (start + tick) before p held
    exact (ih (fun e h => access e (List.mem_cons_of_mem _ h))).trans same

structure ReversalRun {profile : Profile} {base : Val} {s entry : Cpu} (c : Invocation profile base s) (ready : ReversalReady profile base s entry)
    (env : Environment c) (tick : Nat) (trace : List Event) (out : Cpu) : Prop where
  ran : ScheduledExecution Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) (c.native_reversal ready).authority
    (shifted env tick (c.reversal_protected ready) (c.reversal_use ready)) 0 entry trace out
  result : Crypto.KzgBitReversal.X86_64.Result (c.native_reversal ready) out
  accesses : ∀ e ∈ trace, CallAccess (callScope (reversalBase profile base) 12 32 entry) (ReportedAccess e.1 e.2.1 e.2.2)
  traceNative : ∃ serial, Replay Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) (c.native_reversal ready).authority
    entry (callCode 12 32) trace serial
  bound : trace.length ≤ Crypto.KzgBitReversal.X86_64.stepBound 12 32

theorem Invocation.run_reversal {profile : Profile} {base : Val} {s entry : Cpu} (c : Invocation profile base s) (ready : ReversalReady profile base s entry)
    (env : Environment c) (tick : Nat) :
    ∃ trace out, ReversalRun c ready env tick trace out := by
  let call := c.native_reversal ready
  let child : call.Environment := shifted env tick (c.reversal_protected ready) (c.reversal_use ready)
  obtain ⟨serial, out, trace, replay, native, bound, result, accesses⟩ := Crypto.KzgBitReversal.X86_64.run_call call child
  exact ⟨trace, out, native, result, accesses, ⟨serial, replay⟩, bound⟩

theorem ReversalRun.keeps {profile : Profile} {base : Val} {s entry out : Cpu} {c : Invocation profile base s} {ready : ReversalReady profile base s entry}
    {env : Environment c} {tick : Nat} {trace : List Event}
    (run : ReversalRun c ready env tick trace out) (p : Val) (owned : (scope profile base s).protected p)
    (outside : ¬(callScope (reversalBase profile base) 12 32 entry).exclusive p) : out.mem.read p = entry.mem.read p :=
  schedule_frame run.ran run.accesses p owned outside

end Crypto.Kzg.Domain.Qualified.X86_64
