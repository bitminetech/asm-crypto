import Proofs.KzgComputeCells.ARMSemantic

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.ComputeCells.ARM64
open Arm64 (State Program)
open Crypto.Baseline (BorrowScope Address)
open Crypto.ARM64.Imported (BorrowEnvironment InstructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule Operation PureOperation)
open Crypto.Kzg.Domain.Qualified.ARM64 (operation_frame)
open Crypto.KzgBitReversal.ARM64 (FramedExecution allowed_cases)

def Holds {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) (p : Address) :=
  ∀ t s, (env.advance t s).mem.cells p = s.mem.cells p

def Unwritten (p : Address) (events : List InstructionObservation) :=
  ∀ e ∈ events, ¬(observedAccessEvent e).writes p

variable {p : Address} {es f : List InstructionObservation}
theorem Unwritten.left (h : Unwritten p (es ++ f)) : Unwritten p es :=
  fun e hit => h e (List.mem_append_left _ hit)
theorem Unwritten.right (h : Unwritten p (es ++ f)) : Unwritten p f :=
  fun e hit => h e (List.mem_append_right _ hit)

theorem linked_keeps {Image : Type} {programs : Image → Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat} {s out : State}
    (run : LinkedSchedule programs env tick s es out) (h : Holds env p)
    (off : Unwritten p es) : out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick s _ op _ rest allowed _ _ _ _ _ tail ih =>
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans
      ((operation_frame allowed (env.advance tick s) p (off _ List.mem_cons_self)).trans (h tick s))

theorem reversal_keeps {image : Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat}
    {s out : Crypto.ARM64.CallFrame.State}
    (run : FramedExecution image env tick s es out) (h : Holds env p) (off : Unwritten p es) :
    out.cpu.mem.cells p = s.cpu.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick s _ op _ allowed _ _ _ _ _ ih =>
    have instruction : Operation op := by
      rcases allowed_cases allowed with ordinary | rfl
      · exact .localStep ordinary
      · exact .pure (PureOperation.variableShiftRight64 .x11 .x11 .x9)
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans
      ((operation_frame instruction (env.advance tick s.cpu) p (off _ List.mem_cons_self)).trans (h tick s.cpu))

open Crypto.Kzg.ExtendedCells.ARM64 in
theorem sweep_keeps {base : Address} {s u out : State} {c : Invocation base s} {env : Environment base s}
    {fpcr : BitVec 32} {i tick : Nat} (run : Sweep c env fpcr i tick u es out)
    (h : Holds env p) (off : Unwritten p es) : out.mem.cells p = u.mem.cells p := by
  induction run with
  | nil => rfl
  | more _ head call child bump later ih =>
    exact (ih off.right).trans ((linked_keeps bump.path h off.left.right).trans
      ((linked_keeps child.path h off.left.left.right).trans (linked_keeps head.path h off.left.left.left)))

open Crypto.Kzg.ExtendedCells.ARM64 in
theorem history_keeps {base : Address} {a : Call base} {env : Ambient a} {out : State}
    (run : History a env es out) (h : Holds env.memory p) (off : Unwritten p es) :
    out.mem.cells p = a.cpu.mem.cells p := by
  induction run with
  | start first root _ _ =>
    exact (linked_keeps root.scheduled h off.right).trans (linked_keeps first.scheduled h off.left)
  | wrap prev edge _ ih => exact (linked_keeps edge.path h off.right).trans (ih off.left)
  | transform prev launch path ih => exact (linked_keeps path.path h off.right).trans (ih off.left)
  | reverse prev turn path ih => exact (reversal_keeps path.scheduled h off.right).trans (ih off.left)
  | encode prev sweep ih => exact (sweep_keeps sweep h off.right).trans (ih off.left)
  | finish prev exit _ ih => exact (linked_keeps exit.scheduled h off.right).trans (ih off.left)

open Crypto.Kzg.EvalToCoeff.ARM64 in
theorem transform_keeps {base : Address} {a : Call base} {env : Ambient a} {out : State}
    (run : Scheduled a env f es out) (h : Holds env.memory p) (off : Unwritten p es) :
    out.mem.cells p = a.cpu.mem.cells p := by
  cases run with
  | phases first root wrap bit third launch path limit last =>
    exact (linked_keeps last.scheduled h off.right).trans
      ((linked_keeps path.path h off.left.right).trans
       ((linked_keeps third.run h off.left.left.right).trans
        ((reversal_keeps bit.scheduled h off.left.left.left.right).trans
         ((linked_keeps wrap.run h off.left.left.left.left.right).trans
          ((linked_keeps root.scheduled h off.left.left.left.left.left.right).trans
           (linked_keeps first.scheduled h off.left.left.left.left.left.left))))))

#print axioms history_keeps
#print axioms transform_keeps
end Crypto.Kzg.ComputeCells.ARM64
