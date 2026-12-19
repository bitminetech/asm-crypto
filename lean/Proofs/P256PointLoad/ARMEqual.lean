import Proofs.P256PointLoad.ARMAmbient
import Proofs.P256PointLoad.ARMFPCR

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_mem restore_linked_path)
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

def Resources.Environment {base : Address} (c : Resources base) :=
  BorrowEnvironment (borrowScope base c.cpu) (fun _ => True)

structure Outcome {base : BitVec 64} (c : Resources base) (out : State) : Prop where
  returnPC : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (borrowScope base c.cpu).shared p → out.mem.cells p = c.cpu.mem.cells p
  functional : match ethlibReference (initialKey c.cpu) with
    | none => out.readReg64 .x0 = 5#64
    | some expected => out.readReg64 .x0 = 0#64 ∧ outputPoint out (outputAt c.cpu).base = expected

def Executed {base : Address} (c : Resources base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    (∀ fpcr, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
    ∃ serial, LinkedExecution (imageAt base) c.cpu events serial ∧
      (∀ p, ¬(borrowScope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p)

private theorem output_projected {base : BitVec 64} (c : Resources base) {serial actual : State}
    (cells : SameCellsOn (borrowScope base c.cpu).protected serial.mem actual.mem) :
    outputPoint serial (outputAt c.cpu).base = outputPoint actual (outputAt c.cpu).base := by
  have result p (within : (outputAt c.cpu).Contains p) : serial.mem.cells p = actual.mem.cells p :=
    cells p (.inr (.inr within))
  have words := read_limbs_on c.targets.valid result
  have x := words 0 (by change 0 + 32 ≤ 96; decide)
  have y := words 32 (by change 32 + 32 ≤ 96; decide)
  have z := words 64 (by change 64 + 32 ≤ 96; decide)
  simp only [BitVec.add_zero] at x y z
  simp only [outputPoint, x, y, z]


private theorem restore {base : Address} (c : Resources base) (env : c.Environment)
    {events : List InstructionObservation} {out : State}
    (native : LinkedExecution (imageAt base) (clipped c).cpu events out) :
    ∃ actual serial, Executed c env events actual ∧ out = view (borrowScope base c.cpu) serial ∧
      CPUProjection serial = CPUProjection actual ∧
      SameCellsOn (borrowScope base c.cpu).protected serial.mem actual.mem ∧
      (∀ p, ¬(borrowScope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ events, CallAccess (borrowScope base c.cpu) (observedAccessEvent e) := by
  have accesses := native.borrowed_accesses (clipped c).permissions
  obtain ⟨serial, path, restored, frame⟩ := restore_linked_path (scope := borrowScope base c.cpu) native c.cpu rfl
  obtain ⟨actual, scheduled, cpu, memory⟩ := path.scheduled_owned env accesses 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨actual, serial, ⟨scheduled, scheduledFPCR scheduled, serial, path, frame⟩, restored, cpu, memory,
    frame, accesses⟩

theorem realize_full {base : Address} (c : Resources base) (env : c.Environment)
    {out : State} {events : List InstructionObservation}
    (native : LinkedExecution (imageAt base) (clipped c).cpu events out) (result : OrdinaryReturn (clipped c) out) :
    ∃ actual, Executed c env events actual ∧ Outcome c actual ∧
      ∀ e ∈ events, CallAccess (borrowScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨actual, serial, run, restored, cpu, cells, frame, accesses⟩ := restore c env native
  have projected : CPUProjection out = CPUProjection actual := by rw [restored]; exact cpu
  have abi := modeled_abi_of_projection c.cpu (clipped c).cpu out actual rfl projected (call_abi native result.restored)
  have status : actual.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 .x0) projected).symm
  have key : initialKey (clipped c).cpu = initialKey c.cpu := by
    change bytesAt (view (borrowScope base c.cpu) c.cpu).mem (inputAt c.cpu).base = _
    simp only [initialKey, bytesAt, AES128GHASH.RV64.octets, view_mem, restricted_read8]
  have value : outputPoint out (outputAt c.cpu).base = outputPoint actual (outputAt c.cpu).base := by
    rw [restored, ← output_projected c cells]
    simp only [outputPoint, readLimbs_view]
  refine ⟨actual, run, ⟨(congrArg State.pc projected).symm.trans result.restored.pc,
    (congrArg State.status projected).symm.trans result.running, abi, ?_, ?_⟩, accesses⟩
  · intro p shared
    refine (cells p (.inl shared)).symm.trans (frame p ?_)
    obtain ⟨r, member, held⟩ := shared
    rintro (stack | output)
    · exact c.stackShared r member p ⟨stack, held⟩
    · exact c.outputShared r member p ⟨output, held⟩
  · rw [← reference_is_ethlib, status, ← value, ← key]
    exact result.result

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => borrowScope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Outcome
  stepBound _ := 2300
  scheduled := fun call env events out => Executed call env events out
  costed := fun call env _ events out cost =>
    Executed call env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic (clipped a) (clipped b)

namespace p256_point_load

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨events, _, trace, facts, bound⟩ := serial (clipped call)
    obtain ⟨out, native, result, allowed⟩ := realize_full call env trace facts
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨events, _, _, pathA, pathB⟩ := paired_execution same
    obtain ⟨outA, _, runA, _⟩ := restore a envA pathA
    obtain ⟨outB, _, runB, _⟩ := restore b envB pathB
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

end p256_point_load

end Crypto.P256.PointLoad.ARM64

#print axioms Crypto.P256.PointLoad.ARM64.p256_point_load.equal
