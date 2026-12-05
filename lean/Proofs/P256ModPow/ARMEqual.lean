import Proofs.P256ModPow.ARMPublicCall
import Proofs.P256ModPow.ARMSystemFrame
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def Invocation.Environment {base : Word} (call : Invocation base) :=
  BorrowEnvironment (scopeAt base call.cpu) (fun _ => True)

structure Result {base : Word} (call : Invocation base) (out : Arm64.State) : Prop where
  bytes : toLE 32 (readLimbs out.mem (call.cpu.readReg64 .x0)).value = call.expected
  returns : out.pc = call.cpu.readReg64 .lr
  status : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  frame : ∀ p, (scopeAt base call.cpu).protected p → ¬(stack call.cpu).Contains p →
    ¬(destination call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem abi_serial {base : Word} (c : Invocation base) : ModeledCPUABI c.cpu c.returned := by
  have platform := c.system_frame
  refine ⟨?_, c.returned_stack, platform.vectors, platform.fpsr, platform.threadPointer⟩
  funext i
  unfold nonvolatile
  fin_cases i
  · exact platform.regs 18 (by decide)
  · exact c.restore_register 2
  · exact c.restore_register 3
  · exact c.restore_register 4
  · exact c.restore_register 5
  · exact c.restore_register 6
  · exact c.restore_register 7
  · exact c.restore_register 8
  · exact c.restore_register 9
  · exact c.restore_register 10
  · exact c.restore_register 11
  · exact c.restore_register 0
  · exact c.restore_register 1

attribute [local irreducible] Invocation.returned

private theorem project_abi {before serial out : Arm64.State}
    (cpu : CPUProjection serial = CPUProjection out) (save : ModeledCPUABI before serial) :
    ModeledCPUABI before out := by
  have registers : nonvolatile out = nonvolatile serial := by
    funext i
    unfold nonvolatile
    simpa only [projection_read64] using
      (congrArg (fun s : Arm64.State => s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))) cpu).symm
  exact ⟨registers.trans save.nonvolatile, (congrArg Arm64.State.sp cpu).symm.trans save.stack,
    (congrArg Arm64.State.vregs cpu).symm.trans save.vectors,
    (congrArg Arm64.State.fpsr cpu).symm.trans save.fpsr,
    (congrArg Arm64.State.tpidrEl0 cpu).symm.trans save.threadPointer⟩

private theorem assemble {base : Word} (c : Invocation base) {serial out : Arm64.State}
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serial.mem out.mem)
    (bytes : toLE 32 (readLimbs out.mem (c.cpu.readReg64 .x0)).value = c.expected)
    (returns : serial.pc = c.cpu.readReg64 .lr)
    (running : serial.status = .Running)
    (abi : ModeledCPUABI c.cpu serial)
    (frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(destination c.cpu).Contains p →
      serial.mem.cells p = c.cpu.mem.cells p) : Result c out := by
  refine ⟨bytes, (congrArg Arm64.State.pc cpu).symm.trans returns,
    (congrArg Arm64.State.status cpu).symm.trans running, project_abi cpu abi, ?_⟩
  intro p held noStack noOutput
  exact (cells p held).symm.trans (frame p noStack noOutput)

private theorem checked_result {base : Word} (c : Invocation base) {out : Arm64.State}
    (cpu : CPUProjection c.returned = CPUProjection out)
    (cells : SameCellsOn (scopeAt base c.cpu).protected c.returned.mem out.mem) : Result c out :=
  assemble c cpu cells (c.result_bytes cells) c.returned_pc c.returned_status (abi_serial c) c.returned_frame

set_option maxHeartbeats 1300000 in
private theorem scheduled {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu c.trace out ∧ Result c out := by
  obtain ⟨out, native, cpu, cells⟩ := c.execution.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, native, checked_result c cpu cells⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scopeAt base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := 115750
  scheduled := fun {base} call env events out => LinkedSchedule (imageAt base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 call.cpu events out ∧ cost = events.length
  samePublic := SamePublic

theorem equal_of_extent : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, native, result⟩ := scheduled call env
    have allowed := call.execution.borrowed_accesses call.permissions
    exact ⟨out, call.trace, native, call.trace_bound, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _⟩ := scheduled a envA
    obtain ⟨outB, runB, _⟩ := scheduled b envB
    rw [← Invocation.public_trace same] at runB
    exact ⟨outA, outB, a.trace, a.trace.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

namespace p256_mod_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := equal_of_extent

end p256_mod_pow

namespace secp256k1_mod_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := equal_of_extent

end secp256k1_mod_pow

end Crypto.P256.ModPow.ARM64

#print axioms Crypto.P256.ModPow.ARM64.p256_mod_pow.equal
#print axioms Crypto.P256.ModPow.ARM64.secp256k1_mod_pow.equal
