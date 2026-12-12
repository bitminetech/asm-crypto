import Proofs.KzgDomain.Qualified.ARMValue
import Proofs.KzgDomain.Qualified.ARMRootPair
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.Domain.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (CPUProjection InstructionObservation ModeledCPUABI observedAccessEvent
  nonvolatile read8_of_cell projection_read64)
open Crypto.KzgBitReversal (Index address address_in_arena)
open Crypto.HMACSHA256.ARM64 (savedRegister frameReturnEvents)
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Word) where
  cpu : State
  ready : Invocation base cpu

structure PublicCall {base : Word} (a b : Call base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  destination : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

structure Ambient {base : Word} (c : Call base) where
  memory : Environment base c.cpu
  fpcr : BitVec 32

def stepBound : Nat :=
  11 + Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound 4096 + 4 +
    Crypto.KzgBitReversal.ARM64.stepBound 12 32 + 7

inductive Scheduled {base : Word} (c : Call base) (env : Ambient c) :
    List InstructionObservation → State → Prop where
  | phases {initial roots prepare reverse finish : List InstructionObservation}
      {entry middle revEntry reversed out : State}
      (first : FirstCall c.ready env.memory initial entry)
      (root : RootsRun (start := entry) c.ready env.memory initial.length roots middle)
      (wrapper : ReversalWrapper (mid := middle) c.ready env.memory (initial.length + roots.length) prepare revEntry)
      (reversal : ReversalRun wrapper env.fpcr reverse reversed)
      (last : FinishRun (state := reversed) c.ready env.memory
        (initial.length + roots.length + prepare.length + reverse.length) finish out) :
      Scheduled c env ((((initial ++ roots) ++ prepare) ++ reverse) ++ finish) out

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

private abbrev FramedPhase {base : Word} {s : State} (env : Environment base s)
    (fpcr : BitVec 32) (tick : Nat) (before : State) (events : List InstructionObservation) (after : State) :=
  FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩

/-- Every phase frames FPCR at the same physical boundaries and ticks as the linked call. -/
theorem Scheduled.framed {base : Word} {c : Call base} {env : Ambient c} {trace : List InstructionObservation}
    {out : State} (run : Scheduled c env trace out) :
    ∃ (before roots prepare reverse finish : List InstructionObservation) (entry middle ready reversed : State),
      trace = ((((before ++ roots) ++ prepare) ++ reverse) ++ finish) ∧
      FramedPhase env.memory env.fpcr 0 c.cpu before entry ∧
      FramedPhase env.memory env.fpcr before.length entry roots middle ∧
      FramedPhase env.memory env.fpcr (before.length + roots.length) middle prepare ready ∧
      (∃ wrapper : ReversalWrapper (mid := middle) c.ready env.memory (before.length + roots.length) prepare ready,
        Nonempty (ReversalRun wrapper env.fpcr reverse reversed)) ∧
      FramedPhase env.memory env.fpcr (before.length + roots.length + prepare.length + reverse.length) reversed finish out := by
  cases run with
  | phases first root wrapper reverse last =>
    exact ⟨_, _, _, _, _, _, _, _, _, rfl, lift_schedule first.scheduled _,
      lift_schedule root.scheduled _, lift_schedule wrapper.run _, ⟨wrapper, ⟨reverse⟩⟩,
      lift_schedule last.scheduled _⟩

theorem Invocation.executable {base : Word} (call : Call base) (env : Ambient call) :
    ∃ trace out, Scheduled call env trace out := by
  obtain ⟨_, _, first⟩ := call.ready.first_call env.memory
  obtain ⟨_, _, roots⟩ := call.ready.run_roots env.memory _ first.cpu first.cells
  obtain ⟨_, _, wrapper⟩ := roots.reversal_wrapper
  obtain ⟨_, _, ⟨reverse⟩⟩ := roots.run_reversal wrapper env.fpcr
  obtain ⟨out, _, last⟩ := reverse.finish roots
  exact ⟨_, out, .phases first roots wrapper reverse last⟩

private theorem root_entry_fixed (base : Word) (s : State) : FixedCPU s (rootsEntry base s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [rootsEntry, readyRoots, Crypto.HMACSHA256.ARM64.enteredState, Arm64.State.setMem,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x18, Arm64.Reg.x19, Arm64.Reg.x29, Arm64.Reg.lr]

private theorem reversal_entry_fixed (base : Word) (s : State) : FixedCPU s (reversalEntry base s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [reversalEntry, readyReversal, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x18, Arm64.Reg.x19, Arm64.Reg.lr]

private theorem finish_nonvolatile {base : Word} {s start out : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {obs : List InstructionObservation}
    (finished : FinishRun (state := start) c env tick obs out) (fixed : FixedCPU s out) :
    nonvolatile out = nonvolatile s := by
  funext i
  obtain ⟨i, bound⟩ := i
  interval_cases i
  · exact fixed.x18
  · exact finished.saved ⟨2, by decide⟩
  · exact finished.saved ⟨3, by decide⟩
  · exact finished.saved ⟨4, by decide⟩
  · exact finished.saved ⟨5, by decide⟩
  · exact finished.saved ⟨6, by decide⟩
  · exact finished.saved ⟨7, by decide⟩
  · exact finished.saved ⟨8, by decide⟩
  · exact finished.saved ⟨9, by decide⟩
  · exact finished.saved ⟨10, by decide⟩
  · exact finished.saved ⟨11, by decide⟩
  · exact finished.saved ⟨0, by decide⟩
  · exact finished.saved ⟨1, by decide⟩

def outputWord (s out : State) (i : Index 12) : Vector UInt8 32 :=
  Vector.ofFn fun j => UInt8.ofBitVec (out.mem.read8 (address (s.readReg64 .x0) i j))

structure Result (base : Word) (s out : State) : Prop where
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  status : out.readReg64 .x0 = 0
  abi : ModeledCPUABI s out
  value : ∀ i : Index 12, outputWord s out i = reference[i.val]'(by rw [reference_size]; exact i.isLt)
  decoded : ∀ i : Index 12, EthLib.Base.ByteOrder.ofLE (outputWord s out i) < Crypto.Kzg.FrSub.modulus ∧
    Crypto.Kzg.FrInverse.decode (outputWord s out i) =
      (EthLib.Cryptography.Kzg.rootsOfUnityBrp 4096)[i.val]'(by rw [upstream_size]; exact i.isLt)
  frame : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

theorem Scheduled.safe {base : Word} {c : Call base} {env : Ambient c}
    {trace : List InstructionObservation} {out : State} (run : Scheduled c env trace out) :
    trace.length ≤ stepBound ∧ Result base c.cpu out ∧
      ∀ e ∈ trace, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  cases run with
  | @phases before rootEvents prepare reverseEvents finish entry middle revEntry reversed out first root wrapper reverse last =>
    have rootSaved : FixedCPU (rootsEntry base c.cpu) middle :=
      ⟨root.platform.regs 18#5 (by decide), root.platform.vectors, root.platform.fpsr, root.platform.threadPointer⟩
    have rev := reverse.result.registers
    have reverseSaved : FixedCPU reverse.admission.call.cpu reversed :=
      ⟨rev.regs 18#5 (by decide), rev.vectors, rev.fpsr, rev.threadPointer⟩
    rw [reverse.admission.cpu] at reverseSaved
    have fixed := (root_entry_fixed base c.cpu).trans (rootSaved.trans
      ((reversal_entry_fixed base middle).trans ((FixedCPU.of_projection wrapper.cpu).trans
        (reverseSaved.trans last.platform))))
    have value (i : Index 12) : outputWord c.cpu out i = reference[i.val]'(by rw [reference_size]; exact i.isLt) := by
      apply Vector.ext
      intro j fit
      let index : Fin 32 := ⟨j, fit⟩
      simp only [outputWord, Vector.getElem_ofFn]
      have held : (scope base c.cpu).protected (address (c.cpu.readReg64 .x0) i index) :=
        .inr (.inr (address_in_arena (base := c.cpu.readReg64 .x0) (bits := 12) (stride := 32) c.ready.tableValid _ _))
      rw [← read8_of_cell _ (last.cells _ held)]
      exact permuted_value root reverse i index
    refine ⟨?_, ⟨last.pc, last.live, last.status.trans reverse.result.status,
      ⟨finish_nonvolatile last fixed, last.stack, fixed.vectors, fixed.fpsr, fixed.tls⟩,
      value, ?_, ?_⟩, ?_⟩
    · have firstCount : before.length = 11 := (congrArg List.length first.trace).trans rfl
      have wrapCount : prepare.length = 4 := (congrArg List.length wrapper.trace).trans rfl
      have finalCount : finish.length = 7 := (congrArg List.length last.trace).trans rfl
      simp only [List.length_append, stepBound, firstCount, wrapCount, finalCount]
      have h₁ := root.bound
      have h₂ := reverse.count
      omega
    · intro i
      rw [value i]
      exact canonical_and_decoded i
    · intro p held outside
      have shared : (scope base c.cpu).shared p := by
        rcases held with shared | owned
        · exact shared
        · exact (outside owned).elim
      obtain ⟨_, listed, inside⟩ := shared
      exact (last.cells p held).symm.trans ((reverse.kept p held (fun h => outside (.inr h))).trans
        (root.fixed listed inside))
    · intro e member
      simp only [List.mem_append] at member
      rcases member with (((entry | roots) | prepare) | reversal) | finish
      · exact first.accesses e entry
      · exact widen_access c.ready.rootShare c.ready.rootUse (root.accesses e roots)
      · exact wrapper.accesses e prepare
      · exact reverse.safe e reversal
      · exact last.safe e finish

theorem Scheduled.public_trace {base : Word} {a b : Call base}
    {envA : Ambient a} {envB : Ambient b} {traceA traceB : List InstructionObservation} {outA outB : State}
    (shared : PublicCall a b) (left : Scheduled a envA traceA outA) (right : Scheduled b envB traceB outB) :
    traceA = traceB := by
  cases left with
  | @phases initialA rootsA prepareA revA finishA entryA middleA revEntryA reversedA outA firstA rootA wrapperA reverseA lastA =>
    cases right with
    | @phases initialB rootsB prepareB revB finishB entryB middleB revEntryB reversedB outB firstB rootB wrapperB reverseB lastB =>
      rw [firstA.trace, firstB.trace, wrapperA.trace, wrapperB.trace, reverseA.observations, reverseB.observations,
        lastA.trace, lastB.trace, rootA.stack, rootB.stack]
      have regA := reversal_entry_registers rootA.pc
      have regB := reversal_entry_registers rootB.pc
      have cpuA : CPUProjection reverseA.admission.call.cpu = CPUProjection (reversalEntry base middleA) :=
        (congrArg CPUProjection reverseA.admission.cpu).trans wrapperA.cpu.symm
      have cpuB : CPUProjection reverseB.admission.call.cpu = CPUProjection (reversalEntry base middleB) :=
        (congrArg CPUProjection reverseB.admission.cpu).trans wrapperB.cpu.symm
      have argsA (r : Arm64.Reg) : reverseA.admission.call.cpu.readReg64 r = (reversalEntry base middleA).readReg64 r := by
        simpa only [projection_read64] using congrArg (·.readReg64 r) cpuA
      have argsB (r : Arm64.Reg) : reverseB.admission.call.cpu.readReg64 r = (reversalEntry base middleB).readReg64 r := by
        simpa only [projection_read64] using congrArg (·.readReg64 r) cpuB
      have pointerA := (argsA .x0).trans (regA.2.2.1.trans
        ((rootA.saved ⟨2, by decide⟩).trans (roots_entry_registers base a.cpu).2.2.2.2.1))
      have pointerB := (argsB .x0).trans (regB.2.2.1.trans
        ((rootB.saved ⟨2, by decide⟩).trans (roots_entry_registers base b.cpu).2.2.2.2.1))
      have pcA : reverseA.admission.call.cpu.pc = reversalBase base := (congrArg State.pc cpuA).trans regA.1
      have pcB : reverseB.admission.call.cpu.pc = reversalBase base := (congrArg State.pc cpuB).trans regB.1
      have spA : reverseA.admission.call.cpu.sp = localStack a.cpu :=
        (congrArg State.sp cpuA).trans (regA.2.1.trans rootA.stack)
      have spB : reverseB.admission.call.cpu.sp = localStack b.cpu :=
        (congrArg State.sp cpuB).trans (regB.2.1.trans rootB.stack)
      have reverseTrace : Crypto.KzgBitReversal.ARM64.physicalTrace reverseA.admission.call =
          Crypto.KzgBitReversal.ARM64.physicalTrace reverseB.admission.call := by
        simp only [Crypto.KzgBitReversal.ARM64.physicalTrace,
          pcA, pcB, spA, spB,
          pointerA, pointerB, (argsA .x1).trans regA.2.2.2.1, (argsB .x1).trans regB.2.2.2.1,
          (argsA .x2).trans regA.2.2.2.2.1, (argsB .x2).trans regB.2.2.2.2.1,
          (argsA .lr).trans regA.2.2.2.2.2.1, (argsB .lr).trans regB.2.2.2.2.2.1,
          reverseA.admission.bits, reverseA.admission.stride, reverseB.admission.bits, reverseB.admission.stride,
          localStack, shared.stack, shared.destination]
      have before := congrArg (rootsWrapperTrace base) shared.stack
      have roots := paired_roots_trace rootA rootB shared.stack shared.destination
      have prepare := congrArg (fun sp => reversalWrapperTrace base (sp - 96#64)) shared.stack
      have finish : frameReturnEvents (base + 60#64) (localStack a.cpu) 96 (a.cpu.readReg64 .lr) =
          frameReturnEvents (base + 60#64) (localStack b.cpu) 96 (b.cpu.readReg64 .lr) := by
        simp only [localStack, shared.stack, shared.link]
      exact congrArg₂ List.append
        (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append before roots) prepare) reverseTrace)
        finish

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Ambient
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := fun {base} c => Result base c.cpu
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => Scheduled c env trace out
  costed := fun {_} c env profile trace out cost => Scheduled c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_domain

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace, out, ran⟩ := Invocation.executable call env
    obtain ⟨bound, value, safe⟩ := ran.safe
    exact ⟨out, trace, ran, bound, value, fun item hit access member =>
      (List.mem_singleton.mp member).symm ▸ safe item hit⟩
  · intro base a b envA envB shared profile
    obtain ⟨traceA, outA, left⟩ := Invocation.executable a envA
    obtain ⟨traceB, outB, right⟩ := Invocation.executable b envB
    have same := Scheduled.public_trace shared left right
    rw [← same] at right
    exact ⟨outA, outB, traceA, (traceA.map profile).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩

#print axioms equal

end kzg_domain

end Crypto.Kzg.Domain.Qualified.ARM64
