import Proofs.BlsFp2Mul.ARMInvocation
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)

def values (m : Arm64.Memory) (p : Address) : Nat × Nat :=
  (pack (readWords m p 6), pack (readWords m (p + 48#64) 6))

structure Result {base : Address} (c : Invocation base) (out : Arm64.State) : Prop where
  answer : values out.mem (result c.cpu).base =
    reference (encoded c.cpu.mem (left c.cpu).base) (encoded c.cpu.mem (right c.cpu).base)
  returns : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬ (result c.cpu).Contains p →
    ¬ (stackRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem transport {base : Address} (c : Invocation base) {serial out : Arm64.State}
    (facts : Result c serial)
    (registers : CPUProjection serial = CPUProjection out)
    (cells : SameCellsOn (scope base c.cpu).protected serial.mem out.mem) : Result c out := by
  have part (offset : Nat) (limit : offset+48 ≤ 96) :
      readWords out.mem ((result c.cpu).base + BitVec.ofNat 64 offset) 6 =
        readWords serial.mem ((result c.cpu).base + BitVec.ofNat 64 offset) 6 := by
    apply readWords_of_cells ((result c.cpu).base + BitVec.ofNat 64 offset) 6
      (slice_valid (result c.cpu) offset 48 c.resultValid limit (by decide))
    intro p included
    exact (cells p (Or.inr (Or.inl
      (slice_inside (result c.cpu) offset 48 c.resultValid limit (by decide) p included)))).symm
  have first : readWords out.mem (result c.cpu).base 6 = readWords serial.mem (result c.cpu).base 6 := by
    simpa using part 0 (by decide)
  have held := facts.abi
  refine ⟨?_, (congrArg Arm64.State.pc registers).symm.trans facts.returns,
    (congrArg Arm64.State.status registers).symm.trans facts.running, ?_, ?_⟩
  · rw [values, first, part 48 (by decide)]
    exact facts.answer
  · refine ⟨?_, (congrArg Arm64.State.sp registers).symm.trans held.stack,
      (congrArg Arm64.State.vregs registers).symm.trans held.vectors,
      (congrArg Arm64.State.fpsr registers).symm.trans held.fpsr,
      (congrArg Arm64.State.tpidrEl0 registers).symm.trans held.threadPointer⟩
    funext i
    have same : nonvolatile out i = nonvolatile serial i := by
      unfold nonvolatile
      simpa only [projection_read64] using
        (congrArg (fun s : Arm64.State => s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))) registers).symm
    exact same.trans (congrFun held.nonvolatile i)
  · intro p grant outOfResult outOfStack
    exact (cells p grant).symm.trans (facts.frame p grant outOfResult outOfStack)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 1179
  scheduled := fun {base} c env events out => ScheduledExecution (image base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost => ScheduledExecution (image base) env 0 c.cpu events out ∧
    cost = events.length
  samePublic a b := PublicRegisters publicEntry a.cpu b.cpu

set_option maxRecDepth 16000 in
private theorem schedule {base : Address} (c : Invocation base)
    (serial : Result c (runDecoded code c.cpu)) (env : c.Environment) :
    ∃ out events, Replay (image base) c.cpu code events (runDecoded code c.cpu) ∧
      ScheduledExecution (image base) env 0 c.cpu events out ∧
      events.length ≤ 1179 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, walk⟩ := path_of_running c.pc c.codeLoaded serial.running
  obtain ⟨out, machine, regs, cells⟩ := walk.scheduled allowedCode env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, walk, machine, by rw [walk.event_count, exact_decode.2],
    transport c serial regs cells, walk.borrowed_accesses allowedCode c.permissions⟩

theorem equal_of_serial
    (serial : ∀ (base : Address) (c : Invocation base), Result c (runDecoded code c.cpu)) :
    Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, _, machine, bound, result, allowed⟩ := schedule c (serial base c) env
    exact ⟨out, events, machine, bound, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := schedule a (serial base a) envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := schedule b (serial base b) envB
    rw [← public_trace runA runB same] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

end Crypto.BlsFp2Mul.ARM64
