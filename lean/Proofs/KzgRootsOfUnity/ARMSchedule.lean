import Proofs.KzgRootsOfUnity.ARMSerial
import Proofs.KzgFrInverse.ARMSchedule

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI observedAccessEvent CPUProjection SameCellsOn BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Kzg.FrInverse.ARM64 (transfer_abi)
open Crypto.Kzg.FrInverse.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

abbrev Environment {base : Word} {s : State} {order : Nat} (_ : Invocation base s order) :=
  BorrowEnvironment (scope base s order) (fun _ => True)

structure Result {base : Word} {s : State} {order : Nat} (c : Invocation base s order) (out : State) : Prop where
  returns : out.pc = s.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI s out
  value : ∀ i : Fin order, toLE 32 (readLimbs out.mem (element (s.readReg64 .x0) i.val).base).value =
    (reference order)[i.val]'(by rw [size_reference]; exact i.isLt)
  frame : ∀ p, (scope base s order).protected p → ¬(scope base s order).exclusive p →
    out.mem.cells p = s.mem.cells p

theorem result_of_schedule {base : Word} {s t out : State} {order : Nat} (c : Invocation base s order)
    (actual : SerialResult base s t order) (projected : CPUProjection t = CPUProjection out)
    (memory : SameCellsOn (scope base s order).protected t.mem out.mem) : Result c out := by
  have pc := congrArg Arm64.State.pc projected
  have live := congrArg Arm64.State.status projected
  refine ⟨pc.symm.trans actual.pc, live.symm.trans actual.live, transfer_abi actual.abi projected, ?_, ?_⟩
  · intro i
    have words : readLimbs t.mem (element (s.readReg64 .x0) i.val).base =
        readLimbs out.mem (element (s.readReg64 .x0) i.val).base :=
      block_read_same _ (element_valid c.destinationValid i.isLt) (by rfl)
        (fun p inside => memory p (.inr (.inr (element_contains c.destinationValid i.isLt inside))))
    rw [← words]
    exact prefix_reference actual.output i
  · intro p held nonexclusive
    exact (memory p held).symm.trans (actual.frame p nonexclusive)

theorem schedule {base : Word} {s t : State} {order : Nat} (c : Invocation base s order)
    (actual : SerialResult base s t order) (env : Environment c) :
    ∃ out events, events.length ≤ stepBound order ∧ LinkedSchedule (imageAt base) env 0 s events out ∧
      Result c out ∧ ∀ event ∈ events, CallAccess (scope base s order) (observedAccessEvent event) := by
  obtain ⟨events, bound, path⟩ := actual.path
  obtain ⟨out, advanced, projected, kept⟩ := path.scheduled env c.permissions 0 s rfl (fun _ _ => rfl)
  exact ⟨out, events, bound, advanced, result_of_schedule c actual projected kept,
    path.borrowed_accesses c.permissions⟩

theorem verified_schedule {base : Word} {s : State} {order : Nat} (c : Invocation base s order)
    (env : Environment c) :
    ∃ out events, events.length ≤ stepBound order ∧ LinkedSchedule (imageAt base) env 0 s events out ∧
      Result c out ∧ ∀ event ∈ events, CallAccess (scope base s order) (observedAccessEvent event) := by
  obtain ⟨t, result⟩ := serial c
  exact schedule c result env

end Crypto.Kzg.RootsOfUnity.ARM64
