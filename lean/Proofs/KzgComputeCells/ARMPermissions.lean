import Proofs.KzgComputeCells.ARMFrame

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

variable {p : Address} {es f : List InstructionObservation}

private theorem permitted_step {op : Arm64.Instr} (allowed : Operation op) (s : State) (p : Address) :
    (Crypto.ChaCha20.ARM64.execute op s).mem.perm p = s.mem.perm p := by
  cases allowed with
  | call => rfl
  | pure effect => rw [effect.keepsMemory]
  | localStep valid => exact Crypto.Poly1305.ARM64.local_permissions op valid _ p

theorem linked_permissions {Image : Type} {programs : Image → Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat} {s out : State}
    (run : LinkedSchedule programs env tick s es out) (h : Holds env p)
    : out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step tick s _ op _ rest allowed _ _ _ _ _ tail ih =>
    exact ih.trans ((permitted_step allowed (env.advance tick s) p).trans
      (by simp only [Arm64.Memory.perm,h tick s]))

theorem reversal_permissions {image : Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat}
    {s out : Crypto.ARM64.CallFrame.State}
    (run : FramedExecution image env tick s es out) (h : Holds env p) :
    out.cpu.mem.perm p = s.cpu.mem.perm p := by
  induction run with
  | nil => rfl
  | @step tick s _ op _ allowed _ _ _ _ _ ih =>
    have instruction : Operation op := by
      rcases allowed_cases allowed with ordinary | rfl
      · exact .localStep ordinary
      · exact .pure (PureOperation.variableShiftRight64 .x11 .x11 .x9)
    exact ih.trans ((permitted_step instruction (env.advance tick s.cpu) p).trans
      (by simp only [Arm64.Memory.perm,h tick s.cpu]))

open Crypto.Kzg.ExtendedCells.ARM64 in
theorem sweep_permissions {base : Address} {s u out : State} {c : Invocation base s} {env : Environment base s}
    {fpcr : BitVec 32} {i tick : Nat} (run : Sweep c env fpcr i tick u es out)
    (h : Holds env p) : out.mem.perm p = u.mem.perm p := by
  induction run with
  | nil => rfl
  | more _ head call child bump later ih =>
    exact (ih).trans ((linked_permissions bump.path h).trans
      ((linked_permissions child.path h).trans (linked_permissions head.path h)))

open Crypto.Kzg.ExtendedCells.ARM64 in
theorem history_permissions {base : Address} {a : Call base} {env : Ambient a} {out : State}
    (run : History a env es out) (h : Holds env.memory p) :
    out.mem.perm p = a.cpu.mem.perm p := by
  induction run with
  | start first root _ _ =>
    exact (linked_permissions root.scheduled h).trans (linked_permissions first.scheduled h)
  | wrap prev edge _ ih => exact (linked_permissions edge.path h).trans (ih)
  | transform prev launch path ih => exact (linked_permissions path.path h).trans (ih)
  | reverse prev turn path ih => exact (reversal_permissions path.scheduled h).trans (ih)
  | encode prev sweep ih => exact (sweep_permissions sweep h).trans (ih)
  | finish prev exit _ ih => exact (linked_permissions exit.scheduled h).trans (ih)

open Crypto.Kzg.EvalToCoeff.ARM64 in
theorem transform_permissions {base : Address} {a : Call base} {env : Ambient a} {out : State}
    (run : Scheduled a env f es out) (h : Holds env.memory p) :
    out.mem.perm p = a.cpu.mem.perm p := by
  cases run with
  | phases first root wrap bit third launch path limit last =>
    exact (linked_permissions last.scheduled h).trans
      ((linked_permissions path.path h).trans
       ((linked_permissions third.run h).trans
        ((reversal_permissions bit.scheduled h).trans
         ((linked_permissions wrap.run h).trans
          ((linked_permissions root.scheduled h).trans
           (linked_permissions first.scheduled h))))))

#print axioms history_permissions
#print axioms transform_permissions
end Crypto.Kzg.ComputeCells.ARM64
