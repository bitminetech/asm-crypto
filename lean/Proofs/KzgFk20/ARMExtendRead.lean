import Proofs.KzgComputeCells.ARMReadable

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


open Crypto.Kzg.ExtendedCells.ARM64 in
theorem sweep_readable {base : Address} {s u out : State} {c : Invocation base s} {env : Environment base s}
    {fpcr : BitVec 32} {i tick : Nat} (run : Sweep c env fpcr i tick u es out)
    (h : Holds env p) : Readable out.mem u.mem p := by
  induction run with
  | nil => exact fun x => x
  | more _ head call child bump later ih =>
    exact (ih).trans ((linked_readable bump.path h).trans
      ((linked_readable child.path h).trans (linked_readable head.path h)))

open Crypto.Kzg.ExtendedCells.ARM64 in
theorem history_readable {base : Address} {a : Call base} {env : Ambient a} {out : State}
    (run : History a env es out) (h : Holds env.memory p) :
    Readable out.mem a.cpu.mem p := by
  induction run with
  | start first root _ _ =>
    exact (linked_readable root.scheduled h).trans (linked_readable first.scheduled h)
  | wrap prev edge _ ih => exact (linked_readable edge.path h).trans (ih)
  | transform prev launch path ih => exact (linked_readable path.path h).trans (ih)
  | reverse prev turn path ih => exact (reversal_readable path.scheduled h).trans (ih)
  | encode prev sweep ih => exact (sweep_readable sweep h).trans (ih)
  | finish prev exit _ ih => exact (linked_readable exit.scheduled h).trans (ih)


#print axioms history_readable
end Crypto.Kzg.ComputeCells.ARM64
