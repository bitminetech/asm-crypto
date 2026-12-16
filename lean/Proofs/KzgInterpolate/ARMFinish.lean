import Proofs.KzgInterpolate.ARMTail
import Proofs.KzgInterpolate.Finish
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace Crypto.Kzg.Interpolate.ARM64

open Arm64 (State Memory)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent codeLoaded_of_cells caller_region_contains_offset caller_region_read runDecoded projection_read64)
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem writeWords_canRead writeWords_word read64_eq_of_cells
  frameReturnEvents restore_code_events restoreState return_code restored_register)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read64 restricted_read)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_read)

theorem FinishReady.chart {initial state : State} (ready : FinishReady initial state) :
    let out := restoreState state 96
    out.pc = initial.readReg64 .lr ∧ out.sp = initial.sp ∧ out.mem = state.mem ∧
      out.status = state.status ∧ out.readReg64 .x0 = state.readReg64 .x0 ∧ FixedCPU state out ∧
      ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val) := by
  refine ⟨ready.saved 1, ?_, rfl, rfl, ?_, ⟨?_, rfl, rfl, rfl⟩, ?_⟩
  · change state.sp + 96#64 = initial.sp
    rw [ready.stack, localStack, BitVec.sub_add_cancel]
  · simp [restoreState, Crypto.HMACSHA256.ARM64.restoreRegs, State.setPC, State.writeReg64,
      State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0]
  · simp [restoreState, Crypto.HMACSHA256.ARM64.restoreRegs, State.setPC, State.writeReg64,
      State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x18]
  · intro i
    exact (restored_register state 96#64 i).trans (ready.saved i)

theorem FinishReady.path {base : Word} {initial state : State} (ready : FinishReady initial state)
    (pc : state.pc = base + 116#64) (live : state.status = .Running)
    (image : (imageAt base .wrapper).CodeLoaded state.mem) :
    LinkedExecution (imageAt base) state
      (frameReturnEvents (base + 116#64) (localStack initial) 96 (initial.readReg64 .lr))
      (restoreState state 96) := by
  have effect : runDecoded finishCode state = restoreState state 96 :=
    return_code state 96#64 ready.aligned ready.readable
  have alive : (runDecoded finishCode state).status = .Running := by rw [effect]; exact live
  have checked := fragments.2.2.2.2.2.2.2.2.2.2
  obtain ⟨obs, replay⟩ := fragment_replay checked pc image alive
  have trace := restore_code_events state 96#64 ready.aligned ready.readable
  have link : state.mem.read64 (state.sp + 8#64) = initial.readReg64 .lr := ready.saved 1
  rw [pc, link, ready.stack] at trace
  rw [replay.decoded_events.trans trace, effect] at replay
  exact replay_linked (routine := Code.wrapper) replay (checkStraightLine_permitted checked)

theorem Invocation.finish_owned {base : Word} {s state : State} (c : Invocation base s)
    (ready : FinishReady s state) (pc : state.pc = base + 116#64) (live : state.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded state.mem) :
    ∀ e ∈ frameReturnEvents (base + 116#64) (localStack s) 96 (s.readReg64 .lr),
      CallAccess (scope base s) (observedAccessEvent e) := by
  let small := view (scope base s) state
  have clipped := restricted_scope (scope base s) state.mem
  have rights : Crypto.HMACSHA256.ARM64.ScopedPermissions (scope base s) small.mem :=
    ⟨clipped.read, clipped.exec, clipped.write⟩
  have exposed : FinishReady s small := by
    refine ⟨ready.stack, ready.aligned, ?_, fun i => (restricted_read64 _ _ _).trans (ready.saved i)⟩
    intro i
    change (restrictMem (scope base s) state.mem).canRead (state.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [restricted_read (fun j hj => by
      rw [ready.stack, ← saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine .inr (.inl (c.saved_inside _ (caller_region_contains_offset _ c.saved_valid _ ?_)))
      change 8 * i.val + j < 96
      have := i.isLt
      omega)]
    exact ready.readable i

  have image : (imageAt base .wrapper).CodeLoaded small.mem := by
    apply code_view loaded
    intro i fit
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    exact .inl ⟨_, listed, caller_region_contains_offset _ (c.fixedValid _ listed) i fit⟩
  exact (exposed.path pc live image).borrowed_accesses rights

structure FinishRun {base : Word} {s state : State} (c : Invocation base s) (env : Environment base s)
    (tick : Nat) (events : List InstructionObservation) (out : State) : Prop where
  scheduled : LinkedSchedule (imageAt base) env tick state events out
  trace : events = frameReturnEvents (base + 116#64) (localStack s) 96 (s.readReg64 .lr)
  safe : ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e)
  pc : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  live : out.status = .Running
  status : out.readReg64 .x0 = state.readReg64 .x0
  platform : FixedCPU state out
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  cells : SameCellsOn (scope base s).protected state.mem out.mem



open Crypto.ARM64.Imported (nonvolatile ModeledCPUABI)
theorem finish_nonvolatile {base : Word} {s start out : State} {c : Invocation base s}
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


theorem Shifting.Run.finish {base : Word} {s u after : State}
    {c : Invocation base s} {env : Environment base s} {tick : Nat} {fpcr : BitVec 32}
    {events : List InstructionObservation} (a : Shifting c env u tick fpcr) (run : a.Run events after)
    (ready : FinishReady s u)
    (fixed : ∀ p, staticRegion base s p → u.mem.cells p = s.mem.cells p) :
    ∃ out, FinishRun (state := after) c env (tick + events.length)
      (frameReturnEvents (base + 116#64) (localStack s) 96 (s.readReg64 .lr)) out := by
  have pc := run.result.pc.trans a.h.link
  have live := run.result.live
  have ready := ready.move c (run.result.abi.stack.trans a.h.stack) (run.saved a)
  have loaded : (imageAt base .wrapper).CodeLoaded after.mem := by
    apply codeLoaded_of_cells (c.code .wrapper)
    intro i fit
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    have hit := caller_region_contains_offset _ (c.fixedValid _ listed) i fit
    exact (run.keep a _ (.inl ⟨_,listed,hit⟩)
      (fun st => c.stackFixed _ listed _ ⟨a.h.stack_inside c _ st,hit⟩)
      (fun data => c.polyFixed _ listed _ ⟨data,hit⟩)).trans
      (fixed _ ⟨codeRegion base,List.mem_cons_self,hit⟩)
  have serial := ready.path pc live loaded
  have safe := c.finish_owned ready pc live loaded
  obtain ⟨out, scheduled, cpu, mem⟩ :=
    serial.scheduled_owned env safe (tick + events.length)
      after rfl (fun _ _ => rfl)
  have facts := ready.chart
  exact ⟨out, scheduled, rfl, safe, (congrArg State.pc cpu).symm.trans facts.1,
    (congrArg State.sp cpu).symm.trans facts.2.1,
    (congrArg State.status cpu).symm.trans (facts.2.2.2.1.trans live),
    (congrArg (·.readReg64 .x0) cpu).symm.trans facts.2.2.2.2.1,
    facts.2.2.2.2.2.1.trans (FixedCPU.of_projection cpu),
    fun i => (congrArg (·.readReg64 (savedRegister i.val)) cpu).symm.trans (facts.2.2.2.2.2.2 i),
    fun p held => (congrArg (·.cells p) facts.2.2.1).symm.trans (mem p held)⟩

end Crypto.Kzg.Interpolate.ARM64
