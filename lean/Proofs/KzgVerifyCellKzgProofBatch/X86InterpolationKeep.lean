import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationFrame
import Proofs.KzgComputeCells.X86Frame

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.Interpolate.X86_64
open X86
open Crypto.X86_64 (Event)
open Crypto.Baseline (Address)
open Crypto.Kzg.ComputeCells.X86_64 (Holds Unwritten linked_keeps roots_keeps reversal_keeps fft_keeps)

open Crypto.Baseline (BorrowScope Authority)
open private Crypto.Kzg.ShiftVals.X86_64.LinkedForm.overlay from Proofs.KzgShiftVals.X86Linked

private theorem shift_keeps {base p : Val} {authority : Authority} {scope : BorrowScope}
    {env : Crypto.X86_64.Environment scope} {tick : Nat} {s t : Cpu} {es : List Event}
    (run : Crypto.Kzg.ShiftVals.X86_64.LinkedSchedule base authority env tick s es t)
    (h : Holds env p) (off : Unwritten p es) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step tick before _ _ _ _ _ live _ form _ _ ih =>
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans
      (((form.overlay (env.memory tick before)).frame live p (off _ List.mem_cons_self)).trans
        (h tick before))

private theorem pow_keeps {base p : Val} {authority : Authority} {scope : BorrowScope}
    {env : Crypto.X86_64.Environment scope} {tick : Nat} {s t : Cpu} {es : List Event}
    (run : Crypto.Kzg.FrPow.X86_64.LinkedSchedule base authority env tick s es t)
    (h : Holds env p) (off : Unwritten p es) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step tick before _ _ _ _ live _ form _ _ ih =>
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans
      (((form.overlay (env.memory tick before)).frame live p (off _ List.mem_cons_self)).trans
        (h tick before))

private theorem inv_keeps {base p : Val} {scope : BorrowScope}
    {env : Crypto.X86_64.Environment scope} {tick : Nat} {t : Cpu} {es : List Event}
    {c : BatchInverse.X86_64.Inversion.Call base}
    (run : BatchInverse.X86_64.Inversion.Nested c env tick es t)
    (h : Holds env p) (off : Unwritten p es) : t.mem.read p = c.cpu.mem.read p := by
  obtain ⟨_,first,last⟩ := run.path
  rw [run.traceEq, BatchInverse.X86_64.Inversion.trace] at off
  exact (pow_keeps last h off.right).trans (linked_keeps first h off.left)

variable {profile : Profile} {base : Val} {a b : FullCall profile base}
  {x : FullEnvironment profile base a.cpu} {y : FullEnvironment profile base b.cpu}
  {log : List Event} {t : Cpu}

theorem Native.keeps {p : Address} (run : Native a x log t)
    (h : Holds x p) (free : ¬(fullScope profile base a.cpu).exclusive p) :
    t.mem.read p = a.cpu.mem.read p := by
  obtain ⟨before,inv,scale,finish,rfl,⟨r⟩⟩ := run
  have off : Unwritten p (traceOf profile base a.cpu before inv scale finish) :=
    fun item hit bad => free ((r.safe.2 item hit).2.1 p bad)
  exact (linked_keeps r.last.ran h off.right).trans
    ((shift_keeps r.shift.path h off.left.right).trans
    ((linked_keeps r.second.ran h off.left.left.right).trans
    ((inv_keeps r.inverse h off.left.left.left.right).trans
    ((linked_keeps r.first.ran h off.left.left.left.left.right).trans
    (r.early.keeps h off.left.left.left.left.left)))))

#print axioms Native.keeps
end Crypto.Kzg.Interpolate.X86_64
