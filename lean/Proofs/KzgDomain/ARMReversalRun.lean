import Proofs.KzgDomain.ARMRootsRun

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State Program)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule Operation PureOperation)
open Crypto.KzgBitReversal (address_in_arena)
open Crypto.KzgBitReversal.ARM64 (ScheduledExecution allowed_cases invocationCode invocation_replay serial_call
  invocation_allowed replay_scheduled borrowed_accesses decoded_frame invocation_bound
  replay_outside invocation_sites)

theorem reversal_frame {base : Word} {parent : BorrowScope}
    {env : BorrowEnvironment parent (fun _ => True)} {child : BorrowScope}
    {share : ∀ p, child.shared p → parent.shared p} {use : ∀ p, child.exclusive p → parent.exclusive p}
    {tick : Nat} {s out : State} {obs : List InstructionObservation}
    (run : ScheduledExecution (imageAt base .reversal) (narrow env child share use) tick s obs out)
    (p : Word) (held : parent.protected p) (outside : ∀ e ∈ obs, ¬(observedAccessEvent e).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick before out op rest allowed _ _ _ _ _ ih =>
    have instruction : Operation op := by
      rcases allowed_cases allowed with ordinary | rfl
      · exact .localStep ordinary
      · exact .pure (PureOperation.variableShiftRight64 .x11 .x11 .x9)
    exact (ih (fun e hit => outside e (List.mem_cons_of_mem _ hit))).trans
      ((operation_frame instruction (env.advance tick before) p (outside _ List.mem_cons_self)).trans
        (env.cells tick before trivial p held).symm)

set_option maxHeartbeats 2500000 in
theorem run_reversal {base : Word} (call : Crypto.KzgBitReversal.ARM64.Invocation (reversalBase base))
    {parent : BorrowScope} (env : BorrowEnvironment parent (fun _ => True))
    (share : ∀ p, (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) call.array).shared p → parent.shared p)
    (use : ∀ p, (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) call.array).exclusive p → parent.exclusive p)
    (tick : Nat) (actual : State) (initialCPU : CPUProjection call.cpu = CPUProjection actual)
    (initialCells : SameCellsOn (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) call.array).protected call.cpu.mem actual.mem) :
    ∃ out obs, ScheduledExecution (imageAt base .reversal)
      (narrow env (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) call.array) share use) tick actual obs out ∧
      obs.length ≤ Crypto.KzgBitReversal.ARM64.stepBound call.bits call.stride ∧
      Crypto.KzgBitReversal.ARM64.Result call out ∧
      obs = Crypto.KzgBitReversal.ARM64.invocationTrace call.cpu.pc call.cpu.sp
        (call.cpu.readReg64 .x0) (call.cpu.readReg64 .lr) call.bits call.stride ∧
      ∀ e ∈ obs, CallAccess (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) call.array) (observedAccessEvent e) := by
  let serial := Crypto.ARM64.Imported.runDecoded (invocationCode call.bits call.stride) call.cpu
  obtain ⟨obs, replay⟩ := invocation_replay call.bits call.stride call.cpu call.pc call.imageLoaded
    call.live call.bitsPositive call.bitsFit call.multiple call.extentFits call.sizeArg call.lengthArg call.grants
  have effect := serial_call call.bits call.stride call.cpu call.bitsPositive call.bitsFit call.multiple
    call.extentFits call.sizeArg call.lengthArg call.grants
  obtain ⟨allowed, frame⟩ := invocation_allowed call.bits call.stride
  let child := narrow env (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) call.array) share use
  obtain ⟨out, scheduled, cpu, memory⟩ := replay_scheduled replay allowed child call.rights tick actual initialCPU initialCells
  have touched := borrowed_accesses replay allowed call.rights
  have cpuEquals (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r :=
    (congrArg (·.readReg64 r) cpu).symm
  have abi := decoded_frame _ call.cpu frame
  refine ⟨out, obs, scheduled, ?_, ⟨?_, (congrArg Arm64.State.pc cpu).symm.trans effect.returns,
    (congrArg Arm64.State.status cpu).symm.trans (effect.live.trans call.live),
    (congrArg Arm64.State.sp cpu).symm.trans effect.stack,
    ⟨fun r saved => (cpuEquals _).trans (abi.regs r saved),
      (congrArg Arm64.State.vregs cpu).symm.trans abi.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans abi.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans abi.threadPointer⟩, ?_⟩, ?_, touched⟩
  · rw [replay.event_count]
    exact invocation_bound _ _
  · rw [← effect.result]
    funext i j
    let p := Crypto.KzgBitReversal.address (call.cpu.readReg64 .x0) i j
    have held : (Crypto.KzgBitReversal.ARM64.scope (reversalBase base) call.array).protected p :=
      .inr (address_in_arena call.extent i j)
    exact Crypto.ARM64.Imported.read8_of_cell p (memory p held).symm
  · intro p held outside
    exact (memory p held).symm.trans
      (replay_outside replay (invocation_sites call.bits call.stride) p
        (fun event seen h => outside ((touched event seen).2.1 p h)))
  · rw [Crypto.KzgCellIndices.ARM64.replay_observations replay]
    exact Crypto.KzgBitReversal.ARM64.invocation_observes call.bits call.stride call.cpu call.live
      call.bitsPositive call.bitsFit call.multiple call.extentFits call.sizeArg call.lengthArg call.grants

end Crypto.Kzg.Domain.ARM64
