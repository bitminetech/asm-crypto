import Proofs.KzgDomain.Qualified.ARMReversalRun
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace Crypto.Kzg.Domain.Qualified.ARM64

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

structure FixedCPU (before after : State) : Prop where
  x18 : after.readReg64 .x18 = before.readReg64 .x18
  vectors : after.vregs = before.vregs
  fpsr : after.fpsr = before.fpsr
  tls : after.tpidrEl0 = before.tpidrEl0

theorem FixedCPU.trans {a b c : State} (first : FixedCPU a b) (last : FixedCPU b c) : FixedCPU a c :=
  ⟨last.x18.trans first.x18, last.vectors.trans first.vectors, last.fpsr.trans first.fpsr, last.tls.trans first.tls⟩

theorem FixedCPU.of_projection {a b : State} (same : CPUProjection a = CPUProjection b) : FixedCPU a b :=
  ⟨(congrArg (·.readReg64 .x18) same).symm, (congrArg State.vregs same).symm,
    (congrArg State.fpsr same).symm, (congrArg State.tpidrEl0 same).symm⟩

structure FinishReady (initial state : State) : Prop where
  stack : state.sp = localStack initial
  aligned : state.spAligned = true
  readable : ∀ i : Fin 12, state.mem.canRead (state.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saved : ∀ i : Fin 12, state.mem.read64 (state.sp + BitVec.ofNat 64 (8 * i.val)) =
    initial.readReg64 (savedRegister i.val)

theorem RootsRun.saved_cell {base : Word} {s start mid : State} {c : Invocation base s}
    {env : Environment base s} {tick : Nat} {events : List InstructionObservation}
    (roots : RootsRun (start := start) c env tick events mid) {p : Word} (inside : (savedArea s).Contains p) :
    mid.mem.cells p = (frameMem s 96).cells p := by
  have held : (scope base s).protected p := .inr (.inl (c.saved_inside p inside))
  have outside : ¬(rootScope base s).exclusive p := by
    rintro (stack | output)
    · exact c.lower_stack_avoids_saves stack inside
    · exact c.stackTable p ⟨c.saved_inside p inside, c.root_output_area ▸ output⟩
  rw [← (roots_entry_registers base s).2.2.2.2.2.2.2]
  exact roots.cells p held outside

theorem ReversalRun.finish_ready {base : Word} {s start mid actual after : State}
    {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {rootEvents wrapperEvents reverseEvents : List InstructionObservation}
    {wrapper : ReversalWrapper (mid := mid) c env (tick + rootEvents.length) wrapperEvents actual}
    {fpcr : BitVec 32}
    (roots : RootsRun (start := start) c env tick rootEvents mid)
    (reverse : ReversalRun wrapper fpcr reverseEvents after) :
    FinishReady s after := by
  have actualSP := (congrArg State.sp wrapper.cpu).symm.trans
    ((reversal_entry_registers roots.pc).2.1.trans roots.stack)
  have stack : after.sp = localStack s := reverse.result.stack.trans
    ((congrArg State.sp reverse.admission.cpu).trans actualSP)
  have copied (p : Word) (slot : (savedArea s).Contains p) :
      after.mem.cells p = (frameMem s 96).cells p :=
    (reverse.kept p (.inr (.inl (c.saved_inside p slot)))
      (fun hit => c.stackTable p ⟨c.saved_inside p slot, hit⟩)).trans (roots.saved_cell slot)
  have readable (p : Word) (slot : (savedArea s).Contains p) : after.mem.canRead p 1 = true := by
    rw [Crypto.ARM64.Imported.canRead_cells_eq after.mem (frameMem s 96) p 1 (fun i fit => by
      have zero : i = 0 := by omega
      simpa [zero] using copied p slot)]
    exact writeWords_canRead s.mem _ _ 12 p 1 (c.stackRead p (c.saved_inside p slot))
  refine ⟨stack, ?_, ?_, ?_⟩
  · simp [State.spAligned, stack, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.local_aligned]
  · intro i
    rw [stack, ← saved_base]
    exact caller_region_read _ _ c.saved_valid readable _ 8
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    rw [stack, ← saved_base]
    have same : after.mem.read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem s 96).read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copied _ (caller_region_contains_offset _ c.saved_valid _ (by
        change 8 * i.val + j.val < 96
        have := i.isLt
        have := j.isLt
        omega))
    rw [same, saved_base]
    exact writeWords_word s.mem _ _ _ i.val i.isLt (by decide)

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
    (pc : state.pc = base + 60#64) (live : state.status = .Running)
    (image : (imageAt base .domain).CodeLoaded state.mem) :
    LinkedExecution (imageAt base) state
      (frameReturnEvents (base + 60#64) (localStack initial) 96 (initial.readReg64 .lr))
      (restoreState state 96) := by
  have effect : runDecoded finishCode state = restoreState state 96 :=
    return_code state 96#64 ready.aligned ready.readable
  have alive : (runDecoded finishCode state).status = .Running := by rw [effect]; exact live
  have checked := fragments.2.2.2.2
  obtain ⟨obs, replay⟩ := fragment_replay checked pc image alive
  have trace := restore_code_events state 96#64 ready.aligned ready.readable
  have link : state.mem.read64 (state.sp + 8#64) = initial.readReg64 .lr := ready.saved 1
  rw [pc, link, ready.stack] at trace
  rw [replay.decoded_events.trans trace, effect] at replay
  exact replay_linked (routine := Code.domain) replay (checkStraightLine_permitted checked)

theorem Invocation.finish_owned {base : Word} {s state : State} (c : Invocation base s)
    (ready : FinishReady s state) (pc : state.pc = base + 60#64) (live : state.status = .Running)
    (loaded : (imageAt base .domain).CodeLoaded state.mem) :
    ∀ e ∈ frameReturnEvents (base + 60#64) (localStack s) 96 (s.readReg64 .lr),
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

  have image : (imageAt base .domain).CodeLoaded small.mem := by
    apply code_view loaded
    intro i fit
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    exact .inl ⟨_, listed, caller_region_contains_offset _ (c.fixedValid _ listed) i fit⟩
  exact (exposed.path pc live image).borrowed_accesses rights

structure FinishRun {base : Word} {s state : State} (c : Invocation base s) (env : Environment base s)
    (tick : Nat) (events : List InstructionObservation) (out : State) : Prop where
  scheduled : LinkedSchedule (imageAt base) env tick state events out
  trace : events = frameReturnEvents (base + 60#64) (localStack s) 96 (s.readReg64 .lr)
  safe : ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e)
  pc : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  live : out.status = .Running
  status : out.readReg64 .x0 = state.readReg64 .x0
  platform : FixedCPU state out
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  cells : SameCellsOn (scope base s).protected state.mem out.mem

theorem ReversalRun.finish {base : Word} {s start mid actual after : State}
    {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {rootEvents wrapperEvents reverseEvents : List InstructionObservation}
    {wrapper : ReversalWrapper (mid := mid) c env (tick + rootEvents.length) wrapperEvents actual}
    {fpcr : BitVec 32}
    (reverse : ReversalRun wrapper fpcr reverseEvents after)
    (roots : RootsRun (start := start) c env tick rootEvents mid) :
    ∃ out events, FinishRun (state := after) c env (tick + rootEvents.length + wrapperEvents.length +
      reverseEvents.length) events out := by
  have ready := reverse.finish_ready roots
  have pc : after.pc = base + 60#64 :=
    reverse.result.returns.trans ((congrArg (·.readReg64 .lr) reverse.admission.cpu).trans
      ((congrArg (·.readReg64 .lr) wrapper.cpu).symm.trans (reversal_entry_registers roots.pc).2.2.2.2.2.1))
  have loaded : (imageAt base .domain).CodeLoaded after.mem := by
    apply codeLoaded_of_cells (c.code .domain)
    intro i fit
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    have hit := caller_region_contains_offset _ (c.fixedValid _ listed) i fit
    exact (reverse.kept _ (.inl ⟨_, listed, hit⟩) (fun table => c.tableFixed _ listed _ ⟨table, hit⟩)).trans
      (roots.fixed listed hit)
  have serial := ready.path pc reverse.result.live loaded
  have safe := c.finish_owned ready pc reverse.result.live loaded
  obtain ⟨out, scheduled, cpu, mem⟩ :=
    serial.scheduled_owned env safe (tick + rootEvents.length + wrapperEvents.length + reverseEvents.length)
      after rfl (fun _ _ => rfl)
  have facts := ready.chart
  exact ⟨out, _, scheduled, rfl, safe, (congrArg State.pc cpu).symm.trans facts.1,
    (congrArg State.sp cpu).symm.trans facts.2.1,
    (congrArg State.status cpu).symm.trans (facts.2.2.2.1.trans reverse.result.live),
    (congrArg (·.readReg64 .x0) cpu).symm.trans facts.2.2.2.2.1,
    facts.2.2.2.2.2.1.trans (FixedCPU.of_projection cpu),
    fun i => (congrArg (·.readReg64 (savedRegister i.val)) cpu).symm.trans (facts.2.2.2.2.2.2 i),
    fun p held => (congrArg (·.cells p) facts.2.2.1).symm.trans (mem p held)⟩

end Crypto.Kzg.Domain.Qualified.ARM64
