import Proofs.KzgComputeCellsAndKzgProofs.ARMBranch
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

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

open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)
structure FinishReady (initial state : State) : Prop where
  stack : state.sp = localStack initial
  aligned : state.spAligned = true
  readable : ∀ i : Fin 12, state.mem.canRead (state.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saved : ∀ i : Fin 12, state.mem.read64 (state.sp + BitVec.ofNat 64 (8 * i.val)) =
    initial.readReg64 (savedRegister i.val)

theorem saved_base (s : State) : (localFrame s).base = localStack s := rfl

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
    {off : Nat} (valid : off = 132 ∨ off = 164) (pc : state.pc = base + BitVec.ofNat 64 off) (live : state.status = .Running)
    (image : (imageAt base .wrapper).CodeLoaded state.mem) :
    LinkedExecution (imageAt base) state
      (frameReturnEvents (base + BitVec.ofNat 64 off) (localStack initial) 96 (initial.readReg64 .lr))
      (restoreState state 96) := by
  have effect : runDecoded finishCode state = restoreState state 96 :=
    return_code state 96#64 ready.aligned ready.readable
  have alive : (runDecoded finishCode state).status = .Running := by rw [effect]; exact live
  have checked : Crypto.Poly1305.ARM64.checkStraightLine Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64.image off finishCode = true := by
    rcases valid with rfl|rfl <;> decide +kernel
  obtain ⟨obs, replay⟩ := fragment_replay checked pc image alive
  have trace := restore_code_events state 96#64 ready.aligned ready.readable
  have link : state.mem.read64 (state.sp + 8#64) = initial.readReg64 .lr := ready.saved 1
  rw [pc, link, ready.stack] at trace
  rw [replay.decoded_events.trans trace, effect] at replay
  exact replay_linked (routine := Code.wrapper) replay (checkStraightLine_permitted checked)

theorem Invocation.finish_owned {base : Word} {s state : State} {size : Nat} (c : Invocation rom base s size)
    (ready : FinishReady s state) {off : Nat} (valid : off = 132 ∨ off = 164) (pc : state.pc = base + BitVec.ofNat 64 off) (live : state.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded state.mem) :
    ∀ e ∈ frameReturnEvents (base + BitVec.ofNat 64 off) (localStack s) 96 (s.readReg64 .lr),
      CallAccess (scope rom base s size) (observedAccessEvent e) := by
  let small := view (scope rom base s size) state
  have clipped := restricted_scope (scope rom base s size) state.mem
  have rights : Crypto.HMACSHA256.ARM64.ScopedPermissions (scope rom base s size) small.mem :=
    ⟨clipped.read, clipped.exec, clipped.write⟩
  have exposed : FinishReady s small := by
    refine ⟨ready.stack, ready.aligned, ?_, fun i => (restricted_read64 _ _ _).trans (ready.saved i)⟩
    intro i
    change (restrictMem (scope rom base s size) state.mem).canRead (state.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [restricted_read (fun j hj => by
      rw [ready.stack, ← saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine .inr (.inl (c.local_inside _ (caller_region_contains_offset _ c.local_valid _ ?_)))
      change 8 * i.val + j < 96
      have := i.isLt
      omega)]
    exact ready.readable i

  have image : (imageAt base .wrapper).CodeLoaded small.mem := by
    apply code_view loaded
    intro i fit
    exact .inl (c.wrapper_fixed i fit)
  exact (exposed.path valid pc live image).borrowed_accesses rights

structure FinishRun (off : Nat) {base : Word} {s state : State} {size : Nat} (c : Invocation rom base s size) (env : Environment rom base s size)
    (tick : Nat) (events : List InstructionObservation) (out : State) : Prop where
  scheduled : LinkedSchedule (imageAt base) env tick state events out
  trace : events = frameReturnEvents (base + BitVec.ofNat 64 off) (localStack s) 96 (s.readReg64 .lr)
  safe : ∀ e ∈ events, CallAccess (scope rom base s size) (observedAccessEvent e)
  pc : out.pc = s.readReg64 .lr
  stack : out.sp = s.sp
  live : out.status = .Running
  status : out.readReg64 .x0 = state.readReg64 .x0
  platform : FixedCPU state out
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  cells : SameCellsOn (scope rom base s size).protected state.mem out.mem



theorem Intact.ready {base : Word} {s after : State} {size : Nat} (c : Invocation rom base s size)
    (h : Intact c after) (r : Resume s s after) : FinishReady s after := by
  have stack := r.stack
  have copied := h.saved
  have readable (p : Word) (slot : (localFrame s).Contains p) : after.mem.canRead p 1 = true := by
    rw [Crypto.ARM64.Imported.canRead_cells_eq after.mem (frameMem s 96) p 1 (fun i fit => by
      have zero : i = 0 := by omega
      simpa [zero] using copied p slot)]
    exact writeWords_canRead s.mem _ _ 12 p 1 (c.readable p (.inr (.inl (c.local_inside p slot))))
  refine ⟨stack, ?_, ?_, ?_⟩
  · simp [State.spAligned, stack, Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask c.local_aligned]
  · intro i
    rw [stack, ← saved_base]
    exact caller_region_read _ _ c.local_valid readable _ 8
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    rw [stack, ← saved_base]
    have same : after.mem.read64 ((localFrame s).base + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem s 96).read64 ((localFrame s).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact copied _ (caller_region_contains_offset _ c.local_valid _ (by
        change 8 * i.val + j.val < 96
        have := i.isLt
        have := j.isLt
        omega))
    rw [same, saved_base]
    exact writeWords_word s.mem _ _ _ i.val i.isLt (by decide)


theorem Intact.finish {base : Word} {s after : State} {size : Nat}
    (c : Invocation rom base s size) (h : Intact c after) (r : Resume s s after) (env : Environment rom base s size) (tick : Nat)
    {off : Nat} (valid : off = 132 ∨ off = 164) (pc : after.pc = base + BitVec.ofNat 64 off) : ∃ out obs, FinishRun off (state := after) c env tick obs out := by
  have live := r.live
  have ready := h.ready c r
  have loaded := h.loaded
  have serial := ready.path valid pc live loaded
  have safe := c.finish_owned ready valid pc live loaded
  obtain ⟨out, scheduled, cpu, mem⟩ :=
    serial.scheduled_owned env safe tick
      after rfl (fun _ _ => rfl)
  have facts := ready.chart
  exact ⟨out, _, scheduled, rfl, safe, (congrArg State.pc cpu).symm.trans facts.1,
    (congrArg State.sp cpu).symm.trans facts.2.1,
    (congrArg State.status cpu).symm.trans (facts.2.2.2.1.trans live),
    (congrArg (·.readReg64 .x0) cpu).symm.trans facts.2.2.2.2.1,
    facts.2.2.2.2.2.1.trans (FixedCPU.of_projection cpu),
    fun i => (congrArg (·.readReg64 (savedRegister i.val)) cpu).symm.trans (facts.2.2.2.2.2.2 i),
    fun p held => (congrArg (·.cells p) facts.2.2.1).symm.trans (mem p held)⟩

#print axioms Intact.finish
end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
