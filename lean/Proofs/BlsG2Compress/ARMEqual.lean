import Proofs.BlsG2Compress.ARMClip
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgFrPow.ARMFPCR
import Proofs.BlsFp2SquareStandard.ARMClipped

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped restore_linked_path readWords_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read64)

set_option maxRecDepth 25000
set_option maxHeartbeats 7300000

def Caller.Environment {base : Address} (c : Caller base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

structure Result {base : Address} (c : Caller base) (out : State) : Prop where
  bytes : outputBytes out.mem (output c.cpu).base = reference (point c.cpu)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def Scheduled {base : Address} (c : Caller base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
  (∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
    ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
  ∃ serial, LinkedExecution (imageAt base) c.cpu events serial ∧
    ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

theorem scheduled_fpcr {base : Address} (c : Caller base) (env : c.Environment)
    {events : List InstructionObservation} {out : State}
    (path : LinkedSchedule (imageAt base) env 0 c.cpu events out) (fpcr : BitVec 32) :
    FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule path fpcr

private theorem realize {base : Address} (c : Caller base) (env : c.Environment)
    {s : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) (clip c).cpu events s)
    (result : SerialResult base (clip c).cpu s) :
    ∃ out, Scheduled c env events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  let small := clip c
  have start : small.cpu = view (scope base c.cpu) c.cpu := rfl
  have owned : ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
    simpa only [show (clip c).cpu = small.cpu from rfl, start, scope_view] using
      path.borrowed_accesses small.permissions
  obtain ⟨serial, native, endpoint, frame⟩ := restore_linked_path path c.cpu start
  obtain ⟨out, scheduled, cpu, memory⟩ := native.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have serialBytes : outputBytes s.mem (output small.cpu).base = outputBytes serial.mem (output c.cpu).base := by
    rw [endpoint]
    simp only [start, output, view_reg, outputBytes, view_mem, restricted_read8]
  have bytes : outputBytes out.mem (output c.cpu).base = outputBytes serial.mem (output c.cpu).base := by
    apply Vector.ext
    intro i fits
    simp only [outputBytes, Vector.getElem_ofFn]
    let p := (output c.cpu).base + BitVec.ofNat 64 i
    have held : (output c.cpu).Contains p :=
      caller_region_contains_offset _ c.validOutput i (by exact fits)
    exact congrArg UInt8.ofBitVec (read8_of_cell p (memory p (.inr (.inl held))).symm)
  have entryProjection : CPUProjection small.cpu = CPUProjection c.cpu := by rw [start]; rfl
  have endProjection : CPUProjection s = CPUProjection out := by rw [endpoint]; exact cpu
  have abi := modeled_abi_of_projection c.cpu small.cpu s out entryProjection endProjection result.abi
  have status : s.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using congrArg (fun state : State => state.readReg64 .x0) endProjection
  have value : outputBytes out.mem (output c.cpu).base = reference (point c.cpu) := by
    rw [bytes, ← serialBytes, result.value, start, point_view]
  refine ⟨out, ⟨scheduled, scheduled_fpcr c env scheduled, serial, native, frame⟩,
    ⟨value, status.symm.trans result.status, ?_, abi, ?_, ?_⟩, owned⟩
  · exact (congrArg State.pc endProjection).symm.trans result.returns
  · exact (congrArg State.status endProjection).symm.trans result.live
  · intro p held awayStack awayOutput
    exact (memory p held).symm.trans (frame p (fun h => h.elim awayOutput awayStack))

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick c := env.accesses tick c trivial
  result := Result
  stepBound := fun _ => 2179 + Crypto.BlsG2Affine.ARM64.instructionBound
  scheduled := Scheduled
  costed := fun c env _ events out cost => Scheduled c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g2_compress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_, _, events, limit, run, _, result, _⟩ := completed_pair (clip c) (clip c) ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨out, scheduled, checked, allowed⟩ := realize c env run result
    exact ⟨out, events, scheduled, limit, checked,
      fun event hit access member => (List.mem_singleton.mp member).symm ▸ allowed event hit⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, _, runA, runB, resultA, resultB⟩ := completed_pair (clip a) (clip b) ⟨same.stack, same.input, same.output, same.returnAddress⟩
    obtain ⟨outA, scheduledA, _, _⟩ := realize a envA runA resultA
    obtain ⟨outB, scheduledB, _, _⟩ := realize b envB runB resultB
    exact ⟨outA, outB, events, events.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

#print axioms equal
#print axioms scheduled_fpcr

end bls_g2_compress
end Crypto.BlsG2Compress.ARM64
