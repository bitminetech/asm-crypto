import Proofs.KzgComputeCells.ARMPermissions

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


def Readable (after before : Arm64.Memory) (p : BitVec 64) :=
  before.canRead p 1 = true → after.canRead p 1 = true

theorem Readable.trans {x y z : Arm64.Memory} (b : Readable z y p) (a : Readable y x p) :
    Readable z x p := fun ok => b (a ok)

theorem Readable.same {x y : Arm64.Memory} (eq : x.cells p = y.cells p) : Readable x y p := by
  have e := Crypto.ARM64.Imported.canRead_cells_eq x y p 1 (by
    intro i hi
    have z : i = 0 := by omega
    simpa [z] using eq)
  exact fun ok => e.trans ok

open Arm64
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (local_cases extraScalar)
open Crypto.HMACSHA256.ARM64 (local_readable)

private theorem permitted_step {op : Arm64.Instr} (allowed : Operation op) (s : State) (p : Address) :
    Readable (execute op s).mem s.mem p := by
  intro readable
  cases allowed with
  | call => exact readable
  | pure effects => rw [effects.keepsMemory]; exact readable
  | localStep valid =>
    rcases local_cases valid with ordinary | extra
    · exact local_readable _ _ p 1 ordinary readable
    · cases op <;> simp only [extraScalar, Bool.false_eq_true] at extra
      all_goals
        simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
        repeat' split
        all_goals exact readable

theorem linked_readable {Image : Type} {programs : Image → Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat} {s out : State}
    (run : LinkedSchedule programs env tick s es out) (h : Holds env p)
    : Readable out.mem s.mem p := by
  induction run with
  | nil => exact fun ok => ok
  | @step tick s _ op _ rest allowed _ _ _ _ _ tail ih =>
    exact ih.trans ((permitted_step allowed (env.advance tick s) p).trans
      (Readable.same (h tick s)))

theorem reversal_readable {image : Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat}
    {s out : Crypto.ARM64.CallFrame.State}
    (run : FramedExecution image env tick s es out) (h : Holds env p) :
    Readable out.cpu.mem s.cpu.mem p := by
  induction run with
  | nil => exact fun ok => ok
  | @step tick s _ op _ allowed _ _ _ _ _ ih =>
    have instruction : Operation op := by
      rcases allowed_cases allowed with ordinary | rfl
      · exact .localStep ordinary
      · exact .pure (PureOperation.variableShiftRight64 .x11 .x11 .x9)
    exact ih.trans ((permitted_step instruction (env.advance tick s.cpu) p).trans
      (Readable.same (h tick s.cpu)))

open Crypto.Kzg.EvalToCoeff.ARM64 in
theorem transform_readable {base : Address} {a : Call base} {env : Ambient a} {out : State}
    (run : Scheduled a env f es out) (h : Holds env.memory p) :
    Readable out.mem a.cpu.mem p := by
  cases run with
  | phases first root wrap bit third launch path limit last =>
    exact (linked_readable last.scheduled h).trans
      ((linked_readable path.path h).trans
       ((linked_readable third.run h).trans
        ((reversal_readable bit.scheduled h).trans
         ((linked_readable wrap.run h).trans
          ((linked_readable root.scheduled h).trans
           (linked_readable first.scheduled h))))))

#print axioms transform_readable
end Crypto.Kzg.ComputeCells.ARM64
