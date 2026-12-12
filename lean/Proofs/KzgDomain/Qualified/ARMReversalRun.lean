import Proofs.KzgDomain.Qualified.ARMReversal

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.Domain.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment InstructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (Operation PureOperation)
open Crypto.KzgBitReversal (Index address address_in_arena entries reversed)
open Crypto.KzgBitReversal.ARM64 (ScheduledExecution FramedExecution allowed_cases)

def narrow {parent : BorrowScope} (env : BorrowEnvironment parent (fun _ => True)) (child : BorrowScope)
    (share : ∀ p, child.shared p → parent.shared p) (use : ∀ p, child.exclusive p → parent.exclusive p) :
    BorrowEnvironment child (fun _ => True) where
  advance := env.advance
  event := env.event
  cpu := env.cpu
  cells tick s active p h :=
    env.cells tick s active p (h.elim (fun hit => .inl (share p hit)) (fun hit => .inr (use p hit)))
  accesses tick s active := by
    have access := env.accesses tick s active
    have held (p : Word) (hit : child.protected p) : parent.protected p :=
      hit.elim (fun h => .inl (share p h)) (fun h => .inr (use p h))
    exact ⟨fun p hit => access.1 p (use p hit), fun p hit => access.2.1 p (held p hit),
      fun p hit => access.2.2.1 p (held p hit), fun p hit => access.2.2.2 p (held p hit)⟩

def shifted {borrow : BorrowScope} (env : BorrowEnvironment borrow (fun _ => True))
    (offset : Nat) : BorrowEnvironment borrow (fun _ => True) where
  advance tick := env.advance (offset + tick)
  event tick := env.event (offset + tick)
  cpu tick := env.cpu (offset + tick)
  cells tick := env.cells (offset + tick)
  accesses tick := env.accesses (offset + tick)

theorem unshift {borrow : BorrowScope} {env : BorrowEnvironment borrow (fun _ => True)}
    {image : Arm64.Program} {offset tick : Nat} {s out : State} {obs : List InstructionObservation}
    (run : ScheduledExecution image (shifted env offset) tick s obs out) :
    ScheduledExecution image env (offset + tick) s obs out := by
  induction run with
  | nil tick s => exact .nil _ _
  | step allowed running fetched global safe _ ih =>
    exact .step allowed running fetched global safe (by simpa only [Nat.add_assoc] using ih)

theorem reversal_frame {base : Word} {parent : BorrowScope}
    {env : BorrowEnvironment parent (fun _ => True)} {child : BorrowScope}
    {share : ∀ p, child.shared p → parent.shared p} {use : ∀ p, child.exclusive p → parent.exclusive p}
    {tick : Nat} {s out : State} {events : List InstructionObservation}
    (run : ScheduledExecution (imageAt base .reversal) (narrow env child share use) tick s events out)
    (p : Word) (held : parent.protected p) (outside : ∀ e ∈ events, ¬(observedAccessEvent e).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick before out op rest allowed _ _ _ _ _ ih =>
    have instruction : Operation op := by
      rcases allowed_cases allowed with ordinary | rfl
      · exact .localStep ordinary
      · exact .pure (PureOperation.variableShiftRight64 .x11 .x11 .x9)
    exact (ih (fun e hit => outside e (List.mem_cons_of_mem _ hit))).trans
      ((operation_frame instruction (env.advance tick before) p (outside _ List.mem_cons_self)).trans
        (env.cells tick before trivial p held).symm)

theorem ReversalAdmission.use {base : Word} {initial actual : State} (admit : ReversalAdmission base initial actual) :
    ∀ p, admit.call.borrow.exclusive p → (scope base initial).exclusive p :=
  fun _ hit => .inr (admit.array ▸ hit)

def ReversalAdmission.environment {base : Word} {initial actual : State}
    (admit : ReversalAdmission base initial actual) (env : Environment base initial) : admit.call.Environment :=
  narrow env admit.call.borrow admit.frame admit.use

structure ReversalRun {base : Word} {s mid actual : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {before : List InstructionObservation}
    (wrapper : ReversalWrapper (mid := mid) c env tick before actual)
    (fpcr : BitVec 32) (events : List InstructionObservation) (out : State) where
  admission : ReversalAdmission base s actual
  scheduled : FramedExecution (imageAt base .reversal) (admission.environment env)
    (tick + before.length) ⟨actual, fpcr⟩ events ⟨out, fpcr⟩
  result : Crypto.KzgBitReversal.ARM64.Result admission.call out
  count : events.length ≤ Crypto.KzgBitReversal.ARM64.stepBound 12 32
  observations : events = Crypto.KzgBitReversal.ARM64.physicalTrace admission.call
  safe : ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e)
  kept : ∀ p, (scope base s).protected p → ¬(table s).Contains p → out.mem.cells p = mid.mem.cells p

theorem RootsRun.run_reversal {base : Word} {s start mid actual : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {rootsObs wrapperObs : List InstructionObservation}
    (roots : RootsRun (start := start) c env tick rootsObs mid)
    (wrapper : ReversalWrapper (mid := mid) c env (tick + rootsObs.length) wrapperObs actual)
    (fpcr : BitVec 32) :
    ∃ out events, Nonempty (ReversalRun wrapper fpcr events out) := by
  obtain ⟨admit⟩ := roots.admit_reversal wrapper
  let offset := tick + rootsObs.length + wrapperObs.length
  let envCall := admit.environment env
  obtain ⟨out, events, native, count, result, owned, trace⟩ :=
    Crypto.KzgBitReversal.ARM64.run_call admit.call (shifted envCall offset)
  have run : ScheduledExecution (imageAt base .reversal) envCall offset actual events out := by
    have path := unshift (env := envCall) (offset := offset) native
    rw [Nat.add_zero, admit.cpu] at path
    exact path
  refine ⟨out, events, ⟨⟨admit, run.withFPCR fpcr, result, ?_, trace,
    fun e hit => widen_access admit.frame admit.use (owned e hit), ?_⟩⟩⟩
  · simpa only [admit.bits, admit.stride] using count
  · intro p held outside
    have noWrite : ∀ e ∈ events, ¬(observedAccessEvent e).writes p := by
      intro e hit writes
      exact outside (admit.array ▸ (owned e hit).2.1 p writes)
    exact (reversal_frame run p held noWrite).trans (wrapper.cells p held).symm

end Crypto.Kzg.Domain.Qualified.ARM64
