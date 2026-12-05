import Proofs.KzgDomain.ARMFrame

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State Program)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)

def narrow {parent : BorrowScope} (env : BorrowEnvironment parent (fun _ => True)) (child : BorrowScope)
    (shared : ∀ p, child.shared p → parent.shared p)
    (exclusive : ∀ p, child.exclusive p → parent.exclusive p) :
    BorrowEnvironment child (fun _ => True) where
  advance := env.advance
  event := env.event
  cpu := env.cpu
  cells tick s active p h :=
    env.cells tick s active p (h.elim (fun hit => .inl (shared p hit)) (fun hit => .inr (exclusive p hit)))
  accesses tick s active := by
    have access := env.accesses tick s active
    have holds (p : Word) (hit : child.protected p) : parent.protected p :=
      hit.elim (fun h => .inl (shared p h)) (fun h => .inr (exclusive p h))
    exact ⟨fun p hit => access.1 p (exclusive p hit), fun p hit => access.2.1 p (holds p hit),
      fun p hit => access.2.2.1 p (holds p hit), fun p hit => access.2.2.2 p (holds p hit)⟩

theorem widen {I J : Type} {images : I → Program} {parentImages : J → Program}
    {parent : BorrowScope} {env : BorrowEnvironment parent (fun _ => True)} {child : BorrowScope}
    {share : ∀ p, child.shared p → parent.shared p} {use : ∀ p, child.exclusive p → parent.exclusive p}
    {tick : Nat} {s out : State} {obs : List InstructionObservation}
    (lift : I → J) (same : ∀ i, images i = parentImages (lift i))
    (run : LinkedSchedule images (narrow env child share use) tick s obs out) :
    LinkedSchedule parentImages env tick s obs out := by
  induction run with
  | nil tick s => exact .nil tick s
  | @step tick s out op tag rest allowed running site fetched global safe tail ih =>
    have hit := same tag
    rw [hit] at site fetched
    exact .step (routine := lift tag) allowed running site fetched global safe ih

theorem Invocation.roots_share {base : Word} {s : State} (c : Invocation base s) :
    ∀ p, (rootsScope base s).shared p → (scope base s).shared p := by
  rintro p ⟨r, listed, hit⟩
  exact ⟨r, c.roots_fixed listed, hit⟩

theorem Invocation.roots_use {base : Word} {s : State} (c : Invocation base s) :
    ∀ p, (rootsScope base s).exclusive p → (scope base s).exclusive p := by
  rintro p (stack | dest)
  · exact .inl (c.root_stack_inside p stack)
  · exact .inr (c.roots_table ▸ dest)

theorem widen_access {parent child : BorrowScope} {e : Crypto.Baseline.AccessEvent}
    (share : ∀ p, child.shared p → parent.shared p) (use : ∀ p, child.exclusive p → parent.exclusive p)
    (access : CallAccess child e) : CallAccess parent e :=
  ⟨fun p read => (access.1 p read).elim (fun h => .inl (share p h)) (fun h => .inr (use p h)),
    fun p write => use p (access.2.1 p write), access.2.2.1, access.2.2.2⟩

structure RootsRun {base : Word} {s : State} (c : Invocation base s) (env : BorrowEnvironment (scope base s) (fun _ => True))
    (tick : Nat) (start : State) (obs : List InstructionObservation) (out : State) : Prop where
  ran : LinkedSchedule (imageAt base) env tick start obs out
  result : Crypto.Kzg.RootsOfUnity.ARM64.Result c.native_roots out
  serial : ∃ final, LinkedExecution (Crypto.Kzg.RootsOfUnity.ARM64.imageAt (rootsBase base))
    (viewedRoots base s) obs final ∧ final.pc = (viewedRoots base s).readReg64 .lr
  accesses : ∀ e ∈ obs, CallAccess (rootsScope base s) (observedAccessEvent e)

theorem Invocation.run_roots {base : Word} {s : State} (c : Invocation base s)
    (env : BorrowEnvironment (scope base s) (fun _ => True)) (tick : Nat) (start : State)
    (cpu : CPUProjection (rootsEntry base s) = CPUProjection start)
    (cells : SameCellsOn (scope base s).protected (rootsEntry base s).mem start.mem) :
    ∃ out obs, obs.length ≤ Crypto.Kzg.RootsOfUnity.ARM64.stepBound 4096 ∧ RootsRun c env tick start obs out := by
  obtain ⟨serial, effects⟩ := Crypto.Kzg.RootsOfUnity.ARM64.serial c.native_roots
  obtain ⟨obs, bound, replay⟩ := effects.path
  let child := narrow env (rootsScope base s) c.roots_share c.roots_use
  have rootCells : SameCellsOn (rootsScope base s).protected (viewedRoots base s).mem start.mem :=
    fun p h => (c.root_view_agrees p h).trans
      (cells p (h.elim (fun hit => .inl (c.roots_share p hit)) (fun hit => .inr (c.roots_use p hit))))
  obtain ⟨out, ran, projected, agrees⟩ := replay.scheduled child c.native_roots.permissions tick start cpu rootCells
  exact ⟨out, obs, bound, widen Code.roots (fun _ => rfl) ran,
    Crypto.Kzg.RootsOfUnity.ARM64.result_of_schedule c.native_roots effects projected agrees,
    ⟨serial, replay, effects.pc⟩, replay.borrowed_accesses c.native_roots.permissions⟩

theorem RootsRun.keeps {base : Word} {start s out : State} {c : Invocation base s}
    {env : BorrowEnvironment (scope base s) (fun _ => True)} {tick : Nat} {obs : List InstructionObservation}
    (run : RootsRun c env tick start obs out) (p : Word) (held : (scope base s).protected p)
    (outside : ¬(rootsScope base s).exclusive p) :
    out.mem.cells p = start.mem.cells p :=
  schedule_frame run.ran p held (fun e hit writes => outside ((run.accesses e hit).2.1 p writes))

end Crypto.Kzg.Domain.ARM64
