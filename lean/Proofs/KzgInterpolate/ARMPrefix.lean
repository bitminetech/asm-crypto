import Proofs.KzgInterpolate.ARMTransform
import Proofs.KzgInterpolate.Answer
import Proofs.KzgInterpolate.ARMRootPair
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.Interpolate.ARM64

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
  roots : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2
  shift : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  destination : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

structure Ambient {base : Word} (c : Call base) where
  memory : Environment base c.cpu
  fpcr : BitVec 32

def stepBound : Nat :=
  13 + Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound 64 + 4 +
    Crypto.KzgBitReversal.ARM64.stepBound 6 32 + 5 + Fft.ARM64.instructionBound 6


inductive Scheduled {base : Word} (c : Call base) (env : Ambient c) (inner : List InstructionObservation) :
    List InstructionObservation → State → Prop where
  | phases {initial roots prepare reverse setup : List InstructionObservation}
      {entry middle revEntry reversed u after : State}
      (first : FirstCall c.ready env.memory initial entry)
      (root : RootsRun (start := entry) c.ready env.memory initial.length roots middle)
      (wrapper : ReversalWrapper (mid := middle) c.ready env.memory (initial.length + roots.length) prepare revEntry)
      (reversal : ReversalRun wrapper env.fpcr reverse reversed)
      (third : FftWrapper (mid := reversed) c.ready env.memory
        (initial.length + roots.length + prepare.length + reverse.length) setup u)
      (a : Launch c.ready env.memory u
        (initial.length + roots.length + prepare.length + reverse.length + setup.length) env.fpcr)
      (run : a.Run inner after) (limit : inner.length ≤ Fft.ARM64.instructionBound 6)
      : Scheduled c env inner (((((initial ++ roots) ++ prepare) ++ reverse) ++ setup) ++ inner) after

def Execution {base : Word} (c : Call base) (env : Ambient c) (e : List InstructionObservation) (out : State) :=
  ∃ inner, Scheduled c env inner e out

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

abbrev FramedPhase {base : Word} {s : State} (env : Environment base s)
    (fpcr : BitVec 32) (tick : Nat) (before : State) (events : List InstructionObservation) (after : State) :=
  FramedSchedule (imageAt base) env modelStep (modelEnvironment env) tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩

/-- Every phase frames FPCR at the same physical boundaries and ticks as the linked call. -/

theorem Scheduled.framed {base : Word} {c : Call base} {env : Ambient c} {inner trace : List InstructionObservation}
    {out : State} (run : Scheduled c env inner trace out) :
    ∃ (before roots prepare reverse setup : List InstructionObservation)
      (entry middle ready reversed u : State),
      trace = (((((before ++ roots) ++ prepare) ++ reverse) ++ setup) ++ inner) ∧
      FramedPhase env.memory env.fpcr 0 c.cpu before entry ∧
      FramedPhase env.memory env.fpcr before.length entry roots middle ∧
      FramedPhase env.memory env.fpcr (before.length + roots.length) middle prepare ready ∧
      (∃ wrapper : ReversalWrapper (mid := middle) c.ready env.memory (before.length + roots.length) prepare ready,
        Nonempty (ReversalRun wrapper env.fpcr reverse reversed)) ∧
      FramedPhase env.memory env.fpcr (before.length + roots.length + prepare.length + reverse.length) reversed setup u ∧
      Fft.ARM64.FramedSchedule (Fft.ARM64.imageAt (fftBase base)) env.memory Fft.ARM64.modelStep
        (Fft.ARM64.modelEnvironment env.memory) (before.length + roots.length + prepare.length + reverse.length + setup.length)
        ⟨u,env.fpcr⟩ inner ⟨out,env.fpcr⟩ := by
  cases run with
  | phases first root wrapper reverse third launch transform _ =>
    exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,lift_schedule first.scheduled _,lift_schedule root.scheduled _,
      lift_schedule wrapper.run _,⟨wrapper,⟨reverse⟩⟩,lift_schedule third.run _,transform.framed⟩

private theorem root_entry_fixed (base : Word) (s : State) : FixedCPU s (rootsEntry base s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [rootsEntry, readyRoots, Crypto.HMACSHA256.ARM64.enteredState, Arm64.State.setMem,
    Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x18, Arm64.Reg.x19, Arm64.Reg.x29, Arm64.Reg.lr]

private theorem reversal_entry_fixed (base : Word) (s : State) : FixedCPU s (reversalEntry base s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [reversalEntry, readyReversal, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x18, Arm64.Reg.x19, Arm64.Reg.lr]

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem FinishReady.move {base : Word} {s before after : State} (ready : FinishReady s before)
    (c : Invocation base s) (stack : after.sp = localStack s)
    (stable : ∀ p, (savedArea s).Contains p → after.mem.cells p = before.mem.cells p) :
    FinishReady s after := by
  have word (i : Fin 12) (j : Nat) (hj : j < 8) :
      after.mem.cells (after.sp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) =
      before.mem.cells (after.sp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) := by
    rw [stack,← saved_base,BitVec.add_assoc,← BitVec.ofNat_add]
    exact stable _ (caller_region_contains_offset _ c.saved_valid _ (by
      change 8 * i.val + j < 96; have := i.isLt;omega))
  refine ⟨stack,?_,?_,?_⟩
  · simp [State.spAligned,stack,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.local_aligned]
  · intro i
    rw [Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ (word i),stack,← ready.stack]
    exact ready.readable i
  · intro i
    apply Eq.trans (read64_eq_of_cells _ (fun j => word i j.val j.isLt))
    rw [stack,← ready.stack]
    exact ready.saved i

private theorem fft_entry_fixed (base : Word) (s : State) : FixedCPU s (fftEntry base s) := by
  have keep (s : State) (n flag link pc : Word) :
      FixedCPU s ((((((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 n).writeReg64 .x2
        (s.readReg64 .x20)).writeReg64 .x3 flag).setPC (s.pc + 16#64) |>.writeReg64 .lr link |>.setPC pc)) := by
    refine ⟨?_, rfl, rfl, rfl⟩
    simp [Arm64.State.setPC,Arm64.State.writeReg64,Arm64.State.readReg64,
      Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.x18]
  exact keep s _ _ _ _


structure Result (base : Word) (s out : State) : Prop where
  pc : out.pc = base + 88#64
  live : out.status = .Running
  ready : FinishReady s out
  platform : FixedCPU s out
  destination : out.readReg64 .x19 = s.readReg64 .x0
  roots : out.readReg64 .x20 = s.readReg64 .x2
  shift : out.readReg64 .x21 = s.readReg64 .x1
  value : Answer (poly s) (table s) s.mem out.mem
  fixed : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → out.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → out.mem.canRead p 1 = true
  perm : ∀ p, (scope base s).protected p → out.mem.perm p = s.mem.perm p

open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_permissions schedule_readable)

open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem Scheduled.safe {base : Word} {c : Call base} {env : Ambient c}
    {inner trace : List InstructionObservation} {out : State} (run : Scheduled c env inner trace out) :
    trace.length ≤ stepBound ∧ Result base c.cpu out ∧
      ∀ e ∈ trace, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  cases run with
  | @phases before rootEvents prepare reverseEvents setup entry middle revEntry reversed u after first root wrapper reverse third a transform limit =>
    have rootSaved : FixedCPU (rootsEntry base c.cpu) middle :=
      ⟨root.platform.regs 18#5 (by decide), root.platform.vectors, root.platform.fpsr, root.platform.threadPointer⟩
    have rev := reverse.result.registers
    have reverseSaved : FixedCPU reverse.admission.call.cpu reversed :=
      ⟨rev.regs 18#5 (by decide), rev.vectors, rev.fpsr, rev.threadPointer⟩
    rw [reverse.admission.cpu] at reverseSaved

    have frozen : FixedCPU u out := by
      have k := transform.result.platform
      exact ⟨k.1,k.2.1,k.2.2.1,k.2.2.2⟩
    have fromSwap := (fft_entry_fixed base reversed).trans ((FixedCPU.of_projection third.cpu).trans
      frozen)
    have fixed := (root_entry_fixed base c.cpu).trans (rootSaved.trans
      ((reversal_entry_fixed base middle).trans ((FixedCPU.of_projection wrapper.cpu).trans
        (reverseSaved.trans fromSwap))))
    have ptr := reverse.arguments root
    have ret := transform.returned a
    have h21 : reversed.readReg64 .x21 = c.cpu.readReg64 .x1 := by
      have kept : reversed.readReg64 .x21 = (reversalEntry base middle).readReg64 .x21 :=
        (rev.regs 21#5 (by decide)).trans
          ((congrArg (·.readReg64 .x21) reverse.admission.cpu).trans
            (congrArg (·.readReg64 .x21) wrapper.cpu).symm)
      have before : (reversalEntry base middle).readReg64 .x21 = middle.readReg64 .x21 := by rfl
      have arg : (readyRoots c.cpu).readReg64 .x21 = c.cpu.readReg64 .x1 := by rfl
      exact kept.trans (before.trans ((root.saved ⟨4,by decide⟩).trans
        ((Crypto.Kzg.FrFromU64.ARM64.branch_reg (readyRoots c.cpu) _ _ 21#5 (by decide)).trans arg)))
    have ready := (reverse.finish_ready root).move c.ready ret.2.1 (fun p h =>
      (transform.saved a p h).trans (third.cells p (.inr (.inl (c.ready.saved_inside p h)))).symm)
    refine ⟨?_, ⟨ret.1,ret.2.2.1,ready,fixed,?_,?_,?_,⟨transform.answer a,transform.roots a⟩,
      fun _ l => transform.fixed a l,?_,?_⟩,?_⟩
    · have firstCount : before.length = 13 := (congrArg List.length first.trace).trans rfl
      have wrapCount : prepare.length = 4 := (congrArg List.length wrapper.trace).trans rfl
      have setupCount : setup.length = 5 := (congrArg List.length third.trace).trans rfl
      simp only [List.length_append, stepBound, firstCount, wrapCount, setupCount]
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) root.bound) (le_refl _))
          reverse.count) (le_refl _)) limit
    · have h : (fftEntry base reversed).readReg64 .x19 = reversed.readReg64 .x19 := by rfl
      exact (transform.result.saved ⟨2,by decide⟩).trans
        ((congrArg (·.readReg64 .x19) third.cpu).symm.trans (h.trans ptr.2.2.1))
    · have h : (fftEntry base reversed).readReg64 .x20 = reversed.readReg64 .x20 := by rfl
      exact (transform.result.saved ⟨3,by decide⟩).trans
        ((congrArg (·.readReg64 .x20) third.cpu).symm.trans (h.trans ptr.2.2.2))
    · have h : (fftEntry base reversed).readReg64 .x21 = reversed.readReg64 .x21 := by rfl
      exact (transform.result.saved ⟨4,by decide⟩).trans
        ((congrArg (·.readReg64 .x21) third.cpu).symm.trans (h.trans h21))
    · exact fun p h grant => schedule_readable transform.path p h (a.h.read p h grant)
    · exact fun p h => (schedule_permissions transform.path p h).trans (a.h.perm p h)
    · intro e member
      simp only [List.mem_append] at member
      rcases member with ((((entry | roots) | prepare) | reversal) | setup) | core
      · exact first.accesses e entry
      · exact widen_access c.ready.rootShare c.ready.rootUse (root.accesses e roots)
      · exact wrapper.accesses e prepare
      · exact reverse.safe e reversal
      · exact third.accesses e setup
      · exact transform.access e core

theorem Scheduled.public_trace {base : Word} {a b : Call base}
    {envA : Ambient a} {envB : Ambient b} {inner traceA traceB : List InstructionObservation} {outA outB : State}
    (shared : PublicCall a b) (left : Scheduled a envA inner traceA outA) (right : Scheduled b envB inner traceB outB) :
    traceA = traceB := by
  cases left with
  | @phases initialA rootsA prepareA revA setupA entryA middleA revEntryA reversedA uA afterA firstA rootA wrapperA reverseA thirdA launchA transformA boundA =>
    cases right with
    | @phases initialB rootsB prepareB revB setupB entryB middleB revEntryB reversedB uB afterB firstB rootB wrapperB reverseB thirdB launchB transformB boundB =>
      rw [firstA.trace, firstB.trace, wrapperA.trace, wrapperB.trace, reverseA.observations, reverseB.observations,
        thirdA.trace, thirdB.trace, rootA.stack, rootB.stack]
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
      have roots := paired_roots_trace rootA rootB shared.stack shared.roots
      have prepare := congrArg (fun sp => reversalWrapperTrace base (sp - 96#64)) shared.stack

      have setup : fftWrapperTrace base reversedA.sp = fftWrapperTrace base reversedB.sp := by
        rw [(reverseA.arguments rootA).2.1,(reverseB.arguments rootB).2.1]
        simp only [localStack,shared.stack]
      exact congrArg₂ List.append (congrArg₂ List.append
        (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append before roots) prepare) reverseTrace)
        setup) rfl

theorem paired_scheduled {base : Word} {a b : Call base}
    (envA : Ambient a) (envB : Ambient b) (shared : PublicCall a b) :
    ∃ trace x y inner, Scheduled a envA inner trace x ∧ Scheduled b envB inner trace y := by
  obtain ⟨_, startA, firstA⟩ := a.ready.first_call envA.memory
  obtain ⟨_, rootsA, rootA⟩ := a.ready.run_roots envA.memory _ firstA.cpu firstA.cells
  obtain ⟨_, prepA, wrapperA⟩ := rootA.reversal_wrapper
  obtain ⟨_, reverseA, ⟨revA⟩⟩ := rootA.run_reversal wrapperA envA.fpcr
  obtain ⟨uA, setupA, thirdA⟩ := revA.fft_wrapper rootA
  let launchA : Launch a.ready envA.memory uA
      (startA.length + rootsA.length + prepA.length + reverseA.length + setupA.length) envA.fpcr :=
    ⟨thirdA.handoff firstA rootA revA,a.image⟩
  obtain ⟨_, startB, firstB⟩ := b.ready.first_call envB.memory
  obtain ⟨_, rootsB, rootB⟩ := b.ready.run_roots envB.memory _ firstB.cpu firstB.cells
  obtain ⟨_, prepB, wrapperB⟩ := rootB.reversal_wrapper
  obtain ⟨_, reverseB, ⟨revB⟩⟩ := rootB.run_reversal wrapperB envB.fpcr
  obtain ⟨uB, setupB, thirdB⟩ := revB.fft_wrapper rootB
  let launchB : Launch b.ready envB.memory uB
      (startB.length + rootsB.length + prepB.length + reverseB.length + setupB.length) envB.fpcr :=
    ⟨thirdB.handoff firstB rootB revB,b.image⟩
  obtain ⟨outA,outB,inner,runA,runB,limit⟩ := launchA.pair launchB
    (by simp only [fftFrame,localStack,shared.stack])
    (by simp only [args,shared.destination,shared.roots])
  have pathA : Scheduled a envA inner
      (((((startA ++ rootsA) ++ prepA) ++ reverseA) ++ setupA) ++ inner) outA :=
    .phases firstA rootA wrapperA revA thirdA launchA runA limit
  have pathB : Scheduled b envB inner
      (((((startB ++ rootsB) ++ prepB) ++ reverseB) ++ setupB) ++ inner) outB :=
    .phases firstB rootB wrapperB revB thirdB launchB runB limit
  have same := Scheduled.public_trace shared pathA pathB
  rw [← same] at pathB
  exact ⟨_,outA,outB,inner,pathA,pathB⟩

end Crypto.Kzg.Interpolate.ARM64
