import Proofs.KzgBlobToPoly.ARMFinish

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Kzg.FrFromBytes.ARM64 (encode)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu c.n) (fun _ => True)

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = BlobToPoly.status (inputs c)
  written : ∀ i < (outputs c).length,
    some (encode (readLimbs out.mem (outputAt c i).base)) = (outputs c)[i]?
  untouched : ∀ i, (outputs c).length ≤ i → i < c.n → ∀ p, (outputAt c i).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scope base c.cpu c.n).protected p → ¬(scope base c.cpu c.n).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out

theorem transport_result {base : Word} {c : Invocation base} {s out : State} {events : List InstructionObservation}
    (ran : SerialResult c s events) (cpu : CPUProjection s = CPUProjection out)
    (cells : SameCellsOn (scope base c.cpu c.n).protected s.mem out.mem) : Result c out := by
  have regs (r : Arm64.Reg) : out.readReg64 r = s.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun u : State => u.readReg64 r) cpu).symm
  refine ⟨(regs _).trans ran.status, ?_, ?_, ?_,
    (congrArg State.pc cpu).symm.trans ran.returned, (congrArg State.status cpu).symm.trans ran.live,
    ⟨?_, (congrArg State.sp cpu).symm.trans ran.abi.stack,
      (congrArg State.vregs cpu).symm.trans ran.abi.vectors,
      (congrArg State.fpsr cpu).symm.trans ran.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans ran.abi.threadPointer⟩⟩
  · intro i within
    have hi := Nat.lt_of_lt_of_le within (outputs_bounded c)
    have agreed : readLimbs s.mem (outputAt c i).base = readLimbs out.mem (outputAt c i).base :=
      read_limbs_same (value_valid c.outputValid hi) (by change 32 ≤ 32; decide)
        (fun p held => cells p (.inr (.inr (value_inside c.outputValid hi p held))))
    rw [← agreed]
    exact ran.output.filled i within
  · intro i hi count p held
    exact (cells p (.inr (.inr (value_inside c.outputValid count p held)))).symm.trans
      (ran.output.untouchedOutput i hi count p held)
  · intro p held away
    exact (cells p held).symm.trans (ran.output.frame p (fun hit => away (.inl hit)) (fun hit => away (.inr hit)))
  · funext i
    exact (regs _).trans (congrFun ran.abi.nonvolatile i)

theorem scheduled {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out events, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
      events.length ≤ 264 * c.n + 21 ∧ Result c out ∧
      ∀ item ∈ events, CallAccess (scope base c.cpu c.n) (observedAccessEvent item) := by
  obtain ⟨s, events, ran⟩ := serial c
  obtain ⟨out, actual, regs, cells⟩ := ran.path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, actual, ran.bounded, transport_result ran regs cells, ran.path.borrowed_accesses c.permissions⟩

end Crypto.Kzg.BlobToPoly.ARM64
