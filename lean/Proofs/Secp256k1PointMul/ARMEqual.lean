import Proofs.KzgFrPow.ARMFPCR
import Proofs.Secp256k1PointMul.ARMTrace
import Proofs.Secp256k1PointMul.ARMPlatform
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.PointMul.ARM64

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation ModeledCPUABI SameCellsOn nonvolatile observedAccessEvent
  projection_read64)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline
open Crypto.Secp256k1.PointAdd (Montgomery)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

def codeRegion (base : BitVec 64) (routine : Image) : Region :=
  let program := imageAt base routine
  ⟨program.base, program.code.length⟩

def borrowScope (base : BitVec 64) (s : State) : BorrowScope where
  shared p :=
    (inputBuffer s).Contains p ∨ (scalarBuffer s).Contains p ∨ (constants base).Contains p ∨
    ∃ routine, (codeRegion base routine).Contains p
  exclusive p := (callerStack s).Contains p ∨ (outputBuffer s).Contains p

structure Call (base : Address) where
  cpu : State
  invocation : Invocation base cpu
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem
  input : Point
  raw : PointAdd.ARM64.readPoint cpu (inputBuffer cpu).base = residues input

abbrev Call.Environment {base : Address} (c : Call base) := BorrowEnvironment (borrowScope base c.cpu) (fun _ => True)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  output : PointAdd.ARM64.readPoint out (outputBuffer c.cpu).base = residues (reference (readLimbs c.cpu.mem (scalarBuffer c.cpu).base).value c.input)
  stack : out.sp = c.cpu.sp
  returns : out.pc = c.cpu.readReg64 .lr
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  live : out.status = .Running
  success : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem result_agrees {base : Address} (c : Call base) {serial out : State}
    (result : Result c.cpu serial (readLimbs c.cpu.mem (scalarBuffer c.cpu).base).value c.input) (abi : ModeledCPUABI c.cpu serial)
    (cpu : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (borrowScope base c.cpu).protected serial.mem out.mem) :
    ScheduledResult c out := by
  refine ⟨?_, (congrArg State.sp cpu).symm.trans result.stack, (congrArg State.pc cpu).symm.trans result.pc,
    ?_, (congrArg State.status cpu).symm.trans result.live, ?_, ?_, ?_⟩
  · have held p (within : (outputBuffer c.cpu).Contains p) : out.mem.cells p = serial.mem.cells p :=
      (cells p (.inr (.inr within))).symm
    have limbs (off : Nat) (fits : off + 32 ≤ 96) :=
      Crypto.P256.PointLoad.read_limbs_on c.invocation.output.valid held off fits
    have same : PointAdd.ARM64.readPoint out (outputBuffer c.cpu).base = PointAdd.ARM64.readPoint serial (outputBuffer c.cpu).base := by
      unfold PointAdd.ARM64.readPoint
      have x := limbs 0 (by decide)
      have y := limbs 32 (by decide)
      have z := limbs 64 (by decide)
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x
      rw [x, y, z]
    exact same.trans result.result
  · intro i
    have reg := (congrArg (fun state : State => state.readReg64 (savedRegister i.val)) cpu).symm
    have actual : out.readReg64 (savedRegister i.val) = serial.readReg64 (savedRegister i.val) := by
      simpa only [projection_read64] using reg
    exact actual.trans (result.saved i)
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
    exact (cells p owned).symm.trans (result.outside p (fun inStack => readonly (.inl inStack))
      (fun inOutput => readonly (.inr inOutput)))

theorem scheduled_fpcr {base : Address} (c : Call base) (env : c.Environment) {out : Arm64.State}
    {events : List InstructionObservation}
    (scheduled : Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out)
    (fpcr : BitVec 32) : FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule scheduled fpcr

def Executed {base : Address} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
  ∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
    ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩

theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {ideal : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.cpu events ideal) (result : Result c.cpu ideal (readLimbs c.cpu.mem (scalarBuffer c.cpu).base).value c.input) :
    ∃ actual, Executed c env events actual ∧ ScheduledResult c actual ∧
      ∀ event ∈ events, CallAccess (borrowScope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨actual, run, cpu, memory⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨actual, ⟨run, scheduled_fpcr c env run⟩, result_agrees c result (call_abi path result) cpu memory, path.borrowed_accesses c.permissions⟩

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
  stepBound _ := 4460354
  scheduled := fun {base} c env events out => Executed c env events out
  costed := fun {base} c env _ events out cost =>
    Executed c env events out ∧ cost = events.length
  samePublic := fun a b => SameEntry a.cpu b.cpu

namespace secp256k1_point_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_, events, path, result, bound, _⟩ := c.invocation.execute c.input c.raw
    obtain ⟨actual, scheduled, correct, access⟩ := realize c env path result
    exact ⟨actual, events, scheduled, bound, correct, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, pathA, pathB, resultA, resultB⟩ :=
      a.invocation.execute_pair b.invocation same a.input b.input a.raw b.raw
    obtain ⟨outA, ranA, _, _⟩ := realize a envA pathA resultA
    obtain ⟨outB, ranB, _, _⟩ := realize b envB pathB resultB
    exact ⟨outA, outB, events, events.length, ⟨ranA, rfl⟩, ⟨ranB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_point_mul
end Crypto.Secp256k1.PointMul.ARM64
