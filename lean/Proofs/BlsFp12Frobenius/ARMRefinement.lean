import Proofs.BlsFp12Frobenius.ARMReturn
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul (whole values element)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.HMACSHA256.ARM64 (savedRegister)

abbrev Call (base : Word) := { c : Invocation base // base.toNat % 4 = 0 }

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (parameters base c.1.cpu) (fun _ => True)

structure ScheduledResult {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : values out.mem (output c.cpu) = reference (element c.cpu.mem (input c.cpu))
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  zero : out.readReg64 .x0 = 0#64
  frame : ∀ p, (parameters base c.cpu).protected p → ¬(parameters base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem transport_result {base : Word} (c : Invocation base) {serial out : Arm64.State}
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (parameters base c.cpu).protected serial.mem out.mem)
    (result : Return c.cpu serial) (frame : PlatformFrame c.cpu serial) : ScheduledResult c out := by
  have register (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  have sameValues : values serial.mem (output c.cpu) = values out.mem (output c.cpu) := by
    apply valueLane_injective
    intro i
    rw [lane_value, lane_value]
    apply congrArg BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (lane_valid c.outputValid i)
    intro p held
    exact cells p (.inr (.inl (lane_inside c.outputValid i p held)))
  have kept : nonvolatile out = nonvolatile c.cpu := by
    funext i
    have frame18 : serial.readReg64 .x18 = c.cpu.readReg64 .x18 :=
      frame.regs 18#5 rfl
    fin_cases i
    · exact (register .x18).trans frame18
    · exact (register .x19).trans (result.restored 2)
    · exact (register .x20).trans (result.restored 3)
    · exact (register .x21).trans (result.restored 4)
    · exact (register .x22).trans (result.restored 5)
    · exact (register .x23).trans (result.restored 6)
    · exact (register .x24).trans (result.restored 7)
    · exact (register .x25).trans (result.restored 8)
    · exact (register .x26).trans (result.restored 9)
    · exact (register .x27).trans (result.restored 10)
    · exact (register .x28).trans (result.restored 11)
    · exact (register .x29).trans (result.restored 0)
    · exact (register .lr).trans (result.restored 1)
  exact ⟨sameValues.symm.trans result.value, (congrArg Arm64.State.pc cpu).symm.trans result.pc,
    ⟨kept, (congrArg Arm64.State.sp cpu).symm.trans result.stack,
      (congrArg Arm64.State.vregs cpu).symm.trans frame.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans frame.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans frame.threadPointer⟩,
    (congrArg Arm64.State.status cpu).symm.trans result.live,
    (congrArg (fun s => s.readReg64 .x0) cpu).symm.trans result.zero,
    fun p held away => (cells p held).symm.trans (result.frame p (fun h => away (.inr h)) (fun h => away (.inl h)))⟩

theorem scheduled_equal {base : Word} (c : Call base) (env : c.Environment) :
    ∃ out events, LinkedSchedule base env 0 c.1.cpu events out ∧ ScheduledResult c.1 out ∧
      events.length = stepsBound ∧ Transcript base c.1.cpu events ∧
      ∀ event ∈ events, CallAccess (parameters base c.1.cpu) (observedAccessEvent event) := by
  obtain ⟨serial, events, path, result, length, transcript⟩ := linked_return c.1 c.2
  obtain ⟨out, schedule, cpu, cells⟩ := path.scheduled env c.1.permissionScope 0 c.1.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, schedule, transport_result c.1 cpu cells result path.platform_frame, length, transcript,
    path.borrowed_accesses c.1.permissionScope⟩

#print axioms scheduled_equal

end Crypto.BlsFp12Frobenius.ARM64
