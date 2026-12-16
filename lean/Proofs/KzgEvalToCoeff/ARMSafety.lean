import Proofs.KzgEvalToCoeff.ARMFinish
import Proofs.KzgEvalToCoeff.Answer
import Proofs.KzgEvalToCoeff.ARMRootPair
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.EvalToCoeff.ARM64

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
  image : FftImage base cpu

structure PublicCall {base : Word} (a b : Call base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  roots : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  destination : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

structure Ambient {base : Word} (c : Call base) where
  memory : Environment base c.cpu
  fpcr : BitVec 32

def stepBound : Nat :=
  13 + Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound 4096 + 4 +
    Crypto.KzgBitReversal.ARM64.stepBound 12 32 + 5 + Fft.ARM64.instructionBound 12 + 7


inductive Scheduled {base : Word} (c : Call base) (env : Ambient c) (inner : List InstructionObservation) :
    List InstructionObservation → State → Prop where
  | phases {initial roots prepare reverse setup finish : List InstructionObservation}
      {entry middle revEntry reversed u after out : State}
      (first : FirstCall c.ready env.memory initial entry)
      (root : RootsRun (start := entry) c.ready env.memory initial.length roots middle)
      (wrapper : ReversalWrapper (mid := middle) c.ready env.memory (initial.length + roots.length) prepare revEntry)
      (reversal : ReversalRun wrapper env.fpcr reverse reversed)
      (third : FftWrapper (mid := reversed) c.ready env.memory
        (initial.length + roots.length + prepare.length + reverse.length) setup u)
      (a : Launch c.ready env.memory u
        (initial.length + roots.length + prepare.length + reverse.length + setup.length) env.fpcr)
      (run : a.Run inner after) (limit : inner.length ≤ Fft.ARM64.instructionBound 12)
      (last : FinishRun (state := after) c.ready env.memory
        (initial.length + roots.length + prepare.length + reverse.length + setup.length + inner.length) finish out) :
      Scheduled c env inner ((((((initial ++ roots) ++ prepare) ++ reverse) ++ setup) ++ inner) ++ finish) out

def Execution {base : Word} (c : Call base) (env : Ambient c) (e : List InstructionObservation) (out : State) :=
  ∃ inner, Scheduled c env inner e out

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

private abbrev FramedPhase {base : Word} {s : State} (env : Environment base s)
    (fpcr : BitVec 32) (tick : Nat) (before : State) (events : List InstructionObservation) (after : State) :=
  FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩

/-- Every phase frames FPCR at the same physical boundaries and ticks as the linked call. -/

theorem Scheduled.framed {base : Word} {c : Call base} {env : Ambient c} {inner trace : List InstructionObservation}
    {out : State} (run : Scheduled c env inner trace out) :
    ∃ (before roots prepare reverse setup finish : List InstructionObservation)
      (entry middle ready reversed u after : State),
      trace = ((((((before ++ roots) ++ prepare) ++ reverse) ++ setup) ++ inner) ++ finish) ∧
      FramedPhase env.memory env.fpcr 0 c.cpu before entry ∧
      FramedPhase env.memory env.fpcr before.length entry roots middle ∧
      FramedPhase env.memory env.fpcr (before.length + roots.length) middle prepare ready ∧
      (∃ wrapper : ReversalWrapper (mid := middle) c.ready env.memory (before.length + roots.length) prepare ready,
        Nonempty (ReversalRun wrapper env.fpcr reverse reversed)) ∧
      FramedPhase env.memory env.fpcr (before.length + roots.length + prepare.length + reverse.length) reversed setup u ∧
      Fft.ARM64.FramedSchedule (Fft.ARM64.imageAt (fftBase base)) env.memory Fft.ARM64.modelStep
        (Fft.ARM64.modelEnvironment env.memory) (before.length + roots.length + prepare.length + reverse.length + setup.length)
        ⟨u,env.fpcr⟩ inner ⟨after,env.fpcr⟩ ∧
      FramedPhase env.memory env.fpcr
        (before.length + roots.length + prepare.length + reverse.length + setup.length + inner.length) after finish out := by
  cases run with
  | phases first root wrapper reverse third launch transform _ last =>
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,lift_schedule first.scheduled _,lift_schedule root.scheduled _,
      lift_schedule wrapper.run _,⟨wrapper,⟨reverse⟩⟩,lift_schedule third.run _,transform.framed,
      lift_schedule last.scheduled _⟩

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


private theorem fft_entry_fixed (base : Word) (s : State) : FixedCPU s (fftEntry base s) := by
  have keep (s : State) (n flag link pc : Word) :
      FixedCPU s ((((((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 n).writeReg64 .x2
        (s.readReg64 .x20)).writeReg64 .x3 flag).setPC (s.pc + 16#64) |>.writeReg64 .lr link |>.setPC pc)) := by
    refine ⟨?_, rfl, rfl, rfl⟩
    simp [Arm64.State.setPC,Arm64.State.writeReg64,Arm64.State.readReg64,
      Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.x18]
  exact keep s _ _ _ _

structure Result (base : Word) (s out : State) : Prop where
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  status : out.readReg64 .x0 = 0
  abi : ModeledCPUABI s out
  value : Answer (poly s) (table s) s.mem out.mem
  frame : ∀ p, (scope base s).protected p → ¬(scope base s).exclusive p → out.mem.cells p = s.mem.cells p

theorem Scheduled.safe {base : Word} {c : Call base} {env : Ambient c}
    {inner trace : List InstructionObservation} {out : State} (run : Scheduled c env inner trace out) :
    trace.length ≤ stepBound ∧ Result base c.cpu out ∧
      ∀ e ∈ trace, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  cases run with
  | @phases before rootEvents prepare reverseEvents setup finish entry middle revEntry reversed u after out first root wrapper reverse third a transform limit last =>
    have rootSaved : FixedCPU (rootsEntry base c.cpu) middle :=
      ⟨root.platform.regs 18#5 (by decide), root.platform.vectors, root.platform.fpsr, root.platform.threadPointer⟩
    have rev := reverse.result.registers
    have reverseSaved : FixedCPU reverse.admission.call.cpu reversed :=
      ⟨rev.regs 18#5 (by decide), rev.vectors, rev.fpsr, rev.threadPointer⟩
    rw [reverse.admission.cpu] at reverseSaved

    have frozen : FixedCPU u after := by
      have k := transform.result.platform
      exact ⟨k.1,k.2.1,k.2.2.1,k.2.2.2⟩
    have fromSwap := (fft_entry_fixed base reversed).trans ((FixedCPU.of_projection third.cpu).trans
      (frozen.trans last.platform))
    have fixed := (root_entry_fixed base c.cpu).trans (rootSaved.trans
      ((reversal_entry_fixed base middle).trans ((FixedCPU.of_projection wrapper.cpu).trans
        (reverseSaved.trans fromSwap))))
    refine ⟨?_, ⟨last.pc, last.live, last.status.trans (transform.returned a).2.2.2,
      ⟨finish_nonvolatile last fixed, last.stack, fixed.vectors, fixed.fpsr, fixed.tls⟩,?_,?_⟩,?_⟩
    · have firstCount : before.length = 13 := (congrArg List.length first.trace).trans rfl
      have wrapCount : prepare.length = 4 := (congrArg List.length wrapper.trace).trans rfl
      have setupCount : setup.length = 5 := (congrArg List.length third.trace).trans rfl
      have finalCount : finish.length = 7 := (congrArg List.length last.trace).trans rfl
      simp only [List.length_append, stepBound, firstCount, wrapCount, setupCount, finalCount]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) root.bound) (le_refl _))
          reverse.count) (le_refl _)) limit) (le_refl _)
    · apply answer_of_cells c.ready.polyValid c.ready.tableValid (transform.answer a) (transform.roots a)
      exact fun p hit => (last.cells p (.inr (.inr hit.symm))).symm
    · intro p held outside
      obtain ⟨r,l,q⟩ := held.elim id (fun h => (outside h).elim)
      exact (last.cells p held).symm.trans (transform.fixed a l p q)
    · intro e member
      simp only [List.mem_append] at member
      rcases member with (((((entry | roots) | prepare) | reversal) | setup) | core) | finish
      · exact first.accesses e entry
      · exact widen_access c.ready.rootShare c.ready.rootUse (root.accesses e roots)
      · exact wrapper.accesses e prepare
      · exact reverse.safe e reversal
      · exact third.accesses e setup
      · exact transform.access e core
      · exact last.safe e finish

end Crypto.Kzg.EvalToCoeff.ARM64
