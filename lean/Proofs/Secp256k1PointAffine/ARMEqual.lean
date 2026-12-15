import Proofs.Secp256k1PointAffine.ARMWrapperTrace
import Proofs.Secp256k1PointAffine.ARMPlatform
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation ModeledCPUABI SameCellsOn nonvolatile
  observedAccessEvent projection_read64)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

def borrowScope (base : Address) (s : State) : BorrowScope where
  shared p := (⟨base, 144⟩ : Region).Contains p ∨
    (Crypto.Secp256k1.ModPow.ARM64.wrapperCode (powerBase base)).Contains p ∨
    (Crypto.Secp256k1.ModPow.ARM64.multiplierCode (powerBase base)).Contains p ∨
    (modulusTable base).Contains p ∨ (exponentTable base).Contains p ∨
    (inputBuffer s).Contains p
  exclusive p := (stackBuffer s).Contains p ∨ (outputBuffer s).Contains p

structure Call (base : Address) where
  cpu : State
  invocation : Invocation base cpu
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem

abbrev Call.Environment {base : Address} (c : Call base) := BorrowEnvironment (borrowScope base c.cpu) (fun _ => True)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  output : readPair out c.cpu = reference c.invocation.inputPoint
  stack : out.sp = c.cpu.sp
  returns : out.pc = c.cpu.readReg64 .lr
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  success : out.readReg64 .x0 = 0
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem result_agrees {base : Address} (c : Call base) {serial out : State}
    (result : Result c.cpu serial c.invocation.inputPoint) (abi : ModeledCPUABI c.cpu serial)
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (borrowScope base c.cpu).protected serial.mem out.mem) :
    ScheduledResult c out := by
  refine ⟨?_, (congrArg State.sp cpu).symm.trans result.stack, (congrArg State.pc cpu).symm.trans result.returns,
    ?_, ?_, (congrArg State.status cpu).symm.trans result.live, ?_, ?_⟩
  · have held p (inside : (outputBuffer c.cpu).Contains p) : out.mem.cells p = serial.mem.cells p :=
      (cells p (.inr (.inr inside))).symm
    have left := Crypto.P256.PointLoad.read_limbs_on c.invocation.output.valid held 0 (by change 0 + 32 ≤ 64; decide)
    have right := Crypto.P256.PointLoad.read_limbs_on c.invocation.output.valid held 32 (by change 32 + 32 ≤ 64; decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at left
    have serialResult := result.output
    unfold readPair at serialResult ⊢
    rw [left, right]
    exact serialResult
  · intro i
    have reg := (congrArg (fun state : State => state.readReg64 (savedRegister i.val)) cpu).symm
    have actual : out.readReg64 (savedRegister i.val) = serial.readReg64 (savedRegister i.val) := by
      simpa only [projection_read64] using reg
    exact actual.trans (result.registers i)
  · have same : out.readReg64 .x0 = serial.readReg64 .x0 := by
      simpa only [projection_read64] using
        (congrArg (fun state : State => state.readReg64 .x0) cpu).symm
    exact same.trans result.success
  · have regs : nonvolatile out = nonvolatile serial := by
      funext i
      unfold nonvolatile
      simpa only [projection_read64] using
        (congrArg (fun state : State => state.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))) cpu).symm
    exact ⟨regs.trans abi.nonvolatile, (congrArg State.sp cpu).symm.trans abi.stack,
      (congrArg State.vregs cpu).symm.trans abi.vectors, (congrArg State.fpsr cpu).symm.trans abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans abi.threadPointer⟩
  · intro p owned readonly
    exact (cells p owned).symm.trans (result.outside p (fun stack => readonly (.inl stack))
      (fun output => readonly (.inr output)))

theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {ideal : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.cpu events ideal) (result : Result c.cpu ideal c.invocation.inputPoint) :
    ∃ actual, LinkedSchedule (imageAt base) env 0 c.cpu events actual ∧ ScheduledResult c actual ∧
      ∀ event ∈ events, CallAccess (borrowScope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨actual, run, cpu, memory⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨actual, run, result_agrees c result (call_abi path result) cpu memory, path.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.accesses tick cpu trivial
  result := ScheduledResult
  stepBound _ := 121067
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SameEntry a.cpu b.cpu

theorem equal_of_extent : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨state, child, path, result, _⟩ := c.invocation.execute
    obtain ⟨actual, scheduled, correct, access⟩ := realize c env path result
    exact ⟨actual, _, scheduled, transcript_bound c.cpu state child, correct,
      fun e he event member => (List.mem_singleton.mp member).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, pathA, pathB, resultA, resultB⟩ := a.invocation.execute_pair b.invocation same
    obtain ⟨outA, ranA, _, _⟩ := realize a envA pathA resultA
    obtain ⟨outB, ranB, _, _⟩ := realize b envB pathB resultB
    exact ⟨outA, outB, events, events.length, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1


end Crypto.Secp256k1.PointAffine.ARM64
