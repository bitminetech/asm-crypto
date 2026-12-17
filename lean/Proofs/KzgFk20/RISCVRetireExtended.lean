import Proofs.KzgFk20.RISCVRealize

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Retirement retire_ops)
namespace Crypto.Kzg.ExtendedCells.RISCV64
variable {base : Addr} {s u t : CPU} {a : Call base} {env : Environment base s}
    {tick i : Nat} {m n : Machine} {es : Trace}

theorem Sweep.retirement_fk {c : Invocation base s}
    (run : Sweep c env i tick m u es n t) : Retirement env.schedule tick m u es n t := by
  induction run with
  | nil => exact .nil ..
  | @more j tick m k l y n u v z w out f tail _ head call child bump _ ih =>
    have a := (retire_ops head.path).append (retire_ops child.path)
    have b := a.append (by simpa only [List.length_append, Nat.add_assoc] using retire_ops bump.path)
    exact b.append (by simpa only [List.length_append, Nat.add_assoc] using ih)

theorem History.retirement_fk {schedule : Environment base a.cpu}
    (run : History a schedule es n t) : Retirement schedule.schedule 0 schedule.machine a.cpu es n t := by
  induction run with
  | start first roots =>
    apply (retire_ops first.ran).append
    rw [Nat.zero_add]
    exact (retire_ops roots.ran).adapt rfl
  | wrap _ edge ih =>
    apply ih.append
    rw [Nat.zero_add]
    exact retire_ops edge.path
  | transform _ _ _ _ retire ih =>
    apply ih.append
    rw [Nat.zero_add]
    exact retire
  | reverse _ _ run ih =>
    apply ih.append
    rw [Nat.zero_add]
    exact (retire_ops run.ran).adapt rfl
  | encode _ sweep ih =>
    apply ih.append
    rw [Nat.zero_add]
    exact sweep.retirement_fk
  | finish _ exit ih =>
    apply ih.append
    rw [Nat.zero_add]
    exact retire_ops exit.ran

#print axioms History.retirement_fk
end Crypto.Kzg.ExtendedCells.RISCV64
