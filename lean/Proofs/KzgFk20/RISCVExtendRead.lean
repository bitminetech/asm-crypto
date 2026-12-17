import Proofs.KzgComputeCells.RISCVReadable

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.ComputeCells.RISCV64
attribute [local irreducible] Crypto.KzgBitReversal.RISCV64.callCode
open Crypto.RISCV64 (CPU Addr MemorySchedule Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op)
open private op_frame from Proofs.KzgFft.RISCVAmbient

variable {p : Addr} {es f : List (List Access)}


private theorem wrapPerm (x : Crypto.X25519.Invert.RISCV64.Op) :
    ∃ op : Op, x.step = op.step ∧ x.accesses = op.accesses := ⟨.core x,rfl,rfl⟩

private theorem liftPolyPerm (x : Crypto.Poly1305.RISCV64.Op) :
    ∃ op : Op, x.step = op.step ∧ x.accesses = op.accesses := ⟨.core (.core (.core x)),rfl,rfl⟩

open Crypto.Kzg.ExtendedCells.RISCV64 in
theorem sweep_readable {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}
    {i tick : Nat} {m n : Machine} (run : Sweep c env i tick m u es n out)
    (h : Holds env.schedule p) : Readable out.mem u.mem p := by
  induction run with
  | nil => exact fun x => x
  | more _ head call child bump later ih =>
    exact (ih).trans ((sail_readable bump.path wrapPerm h).trans
      ((sail_readable child.path liftPolyPerm h).trans (sail_readable head.path wrapPerm h)))

open Crypto.Kzg.ExtendedCells.RISCV64 in
theorem history_readable {base : Addr} {a : Call base} {env : Environment base a.cpu} {out : CPU} {n : Machine}
    (run : History a env es n out) (h : Holds env.schedule p) :
    Readable out.mem a.cpu.mem p := by
  induction run with
  | start first root =>
    exact (sail_readable root.ran (fun x => ⟨x,rfl,rfl⟩) h).trans (sail_readable first.ran wrapPerm h)
  | wrap prev edge ih => exact (sail_readable edge.path wrapPerm h).trans (ih)
  | transform prev launch run path retire ih => exact (fft_readable path h).trans (ih)
  | reverse prev turn path ih => exact (sail_readable path.ran liftPolyPerm h).trans (ih)
  | encode prev sweep ih => exact (sweep_readable sweep h).trans (ih)
  | finish prev exit ih => exact (sail_readable exit.ran wrapPerm h).trans (ih)


#print axioms history_readable
end Crypto.Kzg.ComputeCells.RISCV64
