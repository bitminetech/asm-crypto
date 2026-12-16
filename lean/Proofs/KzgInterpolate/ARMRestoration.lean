import Proofs.KzgInterpolate.ARMReversalRun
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
      (fun hit => c.stackPoly p ⟨c.saved_inside p slot, hit⟩)).trans (roots.saved_cell slot)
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

end Crypto.Kzg.Interpolate.ARM64
