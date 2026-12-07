import Proofs.P256PointLoad.ARMOrdinary
import Proofs.P256PointLoad.ARMPlatform

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (CPUProjection InstructionObservation ModeledCPUABI SameCellsOn nonvolatile observedAccessEvent projection_read64)
open Crypto.ARM64.Linked (LinkedSchedule)

set_option maxRecDepth 14000
set_option maxHeartbeats 9000000

structure Result {base : BitVec 64} (c : Invocation base) (out : State) : Prop where
  returnPC : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : KeepsShared c out
  functional : match reference (initialKey c.cpu) with
    | none => out.readReg64 .x0 = 5#64
    | some expected => out.readReg64 .x0 = 0#64 ∧ outputPoint out (outputAt c.cpu).base = expected

private theorem abi_projected {before serial actual : State}
    (cpu : CPUProjection serial = CPUProjection actual) (abi : ModeledCPUABI before serial) : ModeledCPUABI before actual := by
  have saves : nonvolatile actual = nonvolatile serial := by
    funext i
    unfold nonvolatile
    simpa only [projection_read64] using
      (congrArg (fun s : State => s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))) cpu).symm
  exact ⟨saves.trans abi.nonvolatile, (congrArg State.sp cpu).symm.trans abi.stack,
    (congrArg State.vregs cpu).symm.trans abi.vectors,
    (congrArg State.fpsr cpu).symm.trans abi.fpsr,
    (congrArg State.tpidrEl0 cpu).symm.trans abi.threadPointer⟩

private theorem output_projected {base : BitVec 64} (c : Invocation base) {serial actual : State}
    (cells : SameCellsOn (borrowScope base c.cpu).protected serial.mem actual.mem) :
    outputPoint serial (outputAt c.cpu).base = outputPoint actual (outputAt c.cpu).base := by
  have result p (within : (outputAt c.cpu).Contains p) : serial.mem.cells p = actual.mem.cells p :=
    cells p (.inr (.inr within))
  have words := read_limbs_on c.targets.valid result
  have x := words 0 (by change 0 + 32 ≤ 96; decide)
  have y := words 32 (by change 32 + 32 ≤ 96; decide)
  have z := words 64 (by change 64 + 32 ≤ 96; decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at x y z
  simp only [outputPoint, x, y, z]

theorem scheduled {base : BitVec 64} (c : Invocation base) (environment : c.Environment) :
    ∃ events out, LinkedSchedule (imageAt base) environment 0 c.cpu events out ∧ Result c out ∧ events.length ≤ 2200 ∧
      ∀ event ∈ events, CallAccess (borrowScope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨events, normal, trace, result, count⟩ := serial c
  obtain ⟨out, actual, cpu, cells⟩ := trace.scheduled environment c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have frame : KeepsShared c out := by
    intro region indexed p held
    exact (cells p (.inl ⟨region, indexed, held⟩)).symm.trans (result.frame region indexed p held)
  have status : out.readReg64 .x0 = normal.readReg64 .x0 := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 .x0) cpu).symm
  have returned := (congrArg State.pc cpu).symm.trans result.restored.pc
  have running := (congrArg State.status cpu).symm.trans result.running
  have abi := abi_projected cpu (call_abi trace result.restored)
  refine ⟨events, out, actual, ⟨returned, running, abi, frame, ?_⟩, count, trace.borrowed_accesses c.permissions⟩
  have functional := result.result
  rw [status, ← output_projected c cells]
  exact functional

end Crypto.P256.PointLoad.ARM64
