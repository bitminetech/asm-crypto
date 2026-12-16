import Proofs.KzgComputeCells.X86Semantic
open private localAccesses_overlay from Proofs.KzgFrSub.X86ReplayCore
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.ComputeCells.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess Environment)
open Crypto.X86_64.Linked (LinkedSchedule Family)

def Holds {scope : BorrowScope} (env : Environment scope) (p : Val) :=
  ∀ t s, (env.memory t s).read p = s.mem.read p

def Unwritten (p : Val) (events : List Event) :=
  ∀ e ∈ events, ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p

variable {p : Val} {es f : List Event}
theorem Unwritten.left (h : Unwritten p (es ++ f)) : Unwritten p es :=
  fun e hit => h e (List.mem_append_left _ hit)
theorem Unwritten.right (h : Unwritten p (es ++ f)) : Unwritten p f :=
  fun e hit => h e (List.mem_append_right _ hit)

theorem linked_keeps {Image : Type} {family : Family Image} {a : Authority} {borrow : BorrowScope}
    {env : Environment borrow} {tick : Nat} {s out : Cpu}
    (run : LinkedSchedule family a env tick s es out) (h : Holds env p)
    (off : Unwritten p es) : out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step tick before out r op tail data live fetched form observed grants later ih =>
    let actual : Cpu := {before with mem := env.memory tick before}
    have obs := (family.observes_overlay r before actual.mem op).trans observed
    obtain ⟨effect, writes, applied, _⟩ :=
      family.memory_effect form actual actual.mem data live obs (fun _ _ => rfl)
    have away : ¬effect.touches p := fun hit => off _ List.mem_cons_self (writes p hit)
    have same : (step op actual).mem.read p = before.mem.read p := by
      rw [applied, effect.frame _ _ away]
      exact h tick before
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans same

open Crypto.KzgBitReversal.X86_64 (ScheduledExecution local_memory_effect)
theorem reversal_keeps {bytes : List (Array UInt8)} {entry : Val} {authority : Authority}
    {child : BorrowScope} {env : Environment child} {tick : Nat} {s out : Cpu}
    (path : ScheduledExecution bytes entry authority env tick s es out)
    (h : Holds env p) (off : Unwritten p es) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step tick before out op tail data live fetched form observed grants later ih =>
    let actual : Cpu := {before with mem := env.memory tick before}
    have obs := (Crypto.KzgBitReversal.X86_64.localAccesses_overlay before actual.mem op).trans observed
    obtain ⟨effect, writes, applied, _⟩ :=
      local_memory_effect op actual actual.mem data form live obs (fun _ _ => rfl)
    have away : ¬effect.touches p := fun hit => off _ List.mem_cons_self (writes p hit)
    have same : (step op actual).mem.read p = before.mem.read p := by
      rw [applied, effect.frame _ _ away]
      exact h tick before
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans same


theorem roots_keeps {entry : Val} {authority : Authority} {child : BorrowScope}
    {env : Environment child} {tick : Nat} {s out : Cpu}
    (path : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedSchedule entry authority env tick s es out)
    (h : Holds env p) (off : Unwritten p es) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step tick before out op tail data live fetched form grants later ih =>
    have same := (form.overlay (env.memory tick before)).frame live p (off _ List.mem_cons_self)
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans (same.trans (h tick before))

theorem mul_keeps {entry : Val} {authority : Authority}
    {child : BorrowScope} {env : Environment child} {tick : Nat} {s out : Cpu}
    (path : Crypto.Kzg.FrMul.X86_64.ScheduledExecution entry authority env tick s es out)
    (h : Holds env p) (off : Unwritten p es) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step tick before out op tail data live fetched form observed grants later ih =>
    let actual : Cpu := {before with mem := env.memory tick before}
    have obs := (Crypto.Kzg.FrMul.X86_64.local_accesses_overlay before actual.mem op).trans observed
    obtain ⟨effect, writes, applied, _⟩ :=
      Crypto.Kzg.FrMul.X86_64.memory_effect op actual actual.mem data form live obs (fun _ _ => rfl)
    have away : ¬effect.touches p := fun hit => off _ List.mem_cons_self (writes p hit)
    have same : (step op actual).mem.read p = before.mem.read p := by
      rw [applied, effect.frame _ _ away]
      exact h tick before
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans same

theorem sub_keeps {bytes : List (Array UInt8)} {entry : Val} {authority : Authority}
    {child : BorrowScope} {env : Environment child} {tick : Nat} {s out : Cpu}
    (path : Crypto.Kzg.FrSub.X86_64.ScheduledExecution bytes entry authority env tick s es out)
    (h : Holds env p) (off : Unwritten p es) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step tick before out op tail data live fetched form observed grants later ih =>
    let actual : Cpu := {before with mem := env.memory tick before}
    have obs := (localAccesses_overlay before actual.mem op).trans observed
    obtain ⟨effect, writes, applied, _⟩ :=
      Crypto.P256.ModAdd.X86_64.local_memory_effect actual actual.mem op data form live obs (fun _ _ => rfl)
    have away : ¬effect.touches p := fun hit => off _ List.mem_cons_self (writes p hit)
    have same : (step op actual).mem.read p = before.mem.read p := by
      rw [applied, effect.frame _ _ away]
      exact h tick before
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans same

theorem add_keeps {bytes : List (Array UInt8)} {entry : Val} {authority : Authority}
    {child : BorrowScope} {env : Environment child} {tick : Nat} {s out : Cpu}
    (path : Crypto.P256.ModAdd.X86_64.ScheduledExecution bytes entry authority env tick s es out)
    (h : Holds env p) (off : Unwritten p es) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step tick before out op tail data live fetched form observed grants later ih =>
    let actual : Cpu := {before with mem := env.memory tick before}
    have obs := (localAccesses_overlay before actual.mem op).trans observed
    obtain ⟨effect, writes, applied, _⟩ :=
      Crypto.P256.ModAdd.X86_64.local_memory_effect actual actual.mem op data form live obs (fun _ _ => rfl)
    have away : ¬effect.touches p := fun hit => off _ List.mem_cons_self (writes p hit)
    have same : (step op actual).mem.read p = before.mem.read p := by
      rw [applied, effect.frame _ _ away]
      exact h tick before
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans same


theorem fft_keeps {adx : Bool} {entry : Val} {authority : Authority} {child : BorrowScope}
    {env : Environment child} {tick : Nat} {s out : Cpu}
    (path : Crypto.Kzg.Fft.X86_64.Schedule adx entry authority env tick s es out)
    (h : Holds env p) (off : Unwritten p es) : out.mem.read p = s.mem.read p := by
  induction path with
  | main path => exact linked_keeps path h off
  | reversal path => exact reversal_keeps path h off
  | mul path => exact mul_keeps path h off
  | sub path => exact sub_keeps path h off
  | add path => exact add_keeps path h off
  | append _ _ left right => exact (right off.right).trans (left off.left)

open Crypto.Kzg.ExtendedCells.X86_64 in
theorem sweep_keeps {profile : Profile} {base : Val} {s u out : Cpu} {c : Invocation profile base s}
    {env : Crypto.Kzg.ExtendedCells.X86_64.Environment c} {i tick : Nat} (run : Sweep c env i tick u es out)
    (h : Holds env p) (off : Unwritten p es) : out.mem.read p = u.mem.read p := by
  induction run with
  | nil => rfl
  | more _ head call child bump later ih =>
    exact (ih off.right).trans ((linked_keeps bump.path h off.left.right).trans
      ((linked_keeps child.path h off.left.left.right).trans (linked_keeps head.path h off.left.left.left)))

open Crypto.Kzg.ExtendedCells.X86_64 in
theorem history_keeps {profile : Profile} {base : Val} {a : Call profile base}
    {env : Crypto.Kzg.ExtendedCells.X86_64.Environment a.ready} {out : Cpu}
    (run : History a env es out) (h : Holds env p) (off : Unwritten p es) :
    out.mem.read p = a.cpu.mem.read p := by
  induction run with
  | start first root =>
    exact (roots_keeps root.ran h off.right).trans (linked_keeps first.ran h off.left)
  | wrap prev edge ih => exact (linked_keeps edge.path h off.right).trans (ih off.left)
  | transform prev launch path ih => exact (fft_keeps path.path h off.right).trans (ih off.left)
  | reverse prev turn path ih => exact (reversal_keeps path.ran (fun t s => h _ s) off.right).trans (ih off.left)
  | encode prev sweep ih => exact (sweep_keeps sweep h off.right).trans (ih off.left)
  | finish prev exit ih => exact (linked_keeps exit.ran h off.right).trans (ih off.left)

open Crypto.Kzg.EvalToCoeff.X86_64 in
theorem transform_keeps {profile : Profile} {base : Val} {a : Call profile base}
    {env : Crypto.Kzg.EvalToCoeff.X86_64.Environment a.ready} {out : Cpu}
    (run : Scheduled a env es out) (h : Holds env p) (off : Unwritten p es) :
    out.mem.read p = a.cpu.mem.read p := by
  cases run with
  | phases first root wrap bit third launch path last =>
    exact (linked_keeps last.ran h off.right).trans
      ((fft_keeps path.path h off.left.right).trans
       ((linked_keeps third.ran h off.left.left.right).trans
        ((reversal_keeps bit.ran (fun t s => h _ s) off.left.left.left.right).trans
         ((linked_keeps wrap.ran h off.left.left.left.left.right).trans
          ((roots_keeps root.ran h off.left.left.left.left.left.right).trans
           (linked_keeps first.ran h off.left.left.left.left.left.left))))))

#print axioms history_keeps
#print axioms transform_keeps
end Crypto.Kzg.ComputeCells.X86_64
