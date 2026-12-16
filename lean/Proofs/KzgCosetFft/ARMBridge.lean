import Proofs.KzgCosetFft.ARMTrace
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.KzgDomain.Qualified.ARMFrame

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.CosetFft.ARM64

open Arm64 (State)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_readable schedule_writable schedule_permissions)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent projection_read64 caller_region_contains_offset caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_write restore_linked_path)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)

open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read)
set_option maxHeartbeats 900000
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

theorem project {u v : State} (same : Crypto.ARM64.Imported.CPUProjection u =
    Crypto.ARM64.Imported.CPUProjection v) :
    v.pc = u.pc ∧ v.sp = u.sp ∧ v.status = u.status ∧
      ∀ r, v.readReg64 r = u.readReg64 r := by
  refine ⟨(congrArg State.pc same).symm,(congrArg State.sp same).symm,
    (congrArg State.status same).symm,?_⟩
  intro r
  simpa only [projection_read64] using (congrArg (·.readReg64 r) same).symm

theorem Invocation.wrapper_owned {base : Word} {s : State} (c : Invocation base s) :
    ∀ e ∈ dispatchTrace base s.sp (s.readReg64 .x3) (backward s), CallAccess (scope base s) (observedAccessEvent e) := by
  let small := view (scope base s) s
  have clipped := restricted_scope (scope base s) s.mem
  have permissions : Crypto.HMACSHA256.ARM64.ScopedPermissions (scope base s) small.mem :=
    ⟨clipped.read, clipped.exec, clipped.write⟩
  have stores : (Crypto.Kzg.FrPow.ARM64.SaveGrants small) := by
    refine ⟨c.saves.aligned, c.saves.saveAligned, ?_⟩
    intro i
    change (restrictMem (scope base s) s.mem).canWrite (localStack s + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [← saved_base]
    exact caller_region_write _ _ c.saved_valid
      (fun p hit => restrict_byte_write (sc := scope base s) (.inl (c.saved_inside p hit)) (c.stackWrite p (c.saved_inside p hit)))
      _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  have image : (imageAt base .wrapper).CodeLoaded small.mem := by
    apply code_view (c.code .wrapper)
    intro i fit
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    exact .inl ⟨codeRegion base, listed, caller_region_contains_offset _ (c.fixedValid _ listed) i fit⟩

  have read : (frameMem small 96).canRead (small.readReg64 .x3) 8 = true := by
    have grant := caller_region_read small.mem _ c.valid.mode
      (fun p hit => restrict_byte_read (sc := scope base s) (.inl ⟨_,flag_listed,hit⟩) (c.fixedRead _ flag_listed p hit))
      0 8 (by change 0 + 8 ≤ 8;decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at grant
    exact writeWords_canRead _ _ _ _ _ _ grant
  have flag : (frameMem small 96).read64 (small.readReg64 .x3) = if backward s then 1#64 else 0#64 := by
    refine Eq.trans ?_ ((restricted_read64 (scope base s) s.mem (s.readReg64 .x3)).trans c.inputs.direction)
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    have away := Crypto.ARM64.Imported.caller_outside_delta _ c.saved_valid
      (s.readReg64 .x3 + BitVec.ofNat 64 j.val) (fun hit => c.stackFixed _ flag_listed _
        ⟨c.saved_inside _ hit,caller_region_contains_offset _ c.valid.mode j.val j.isLt⟩)
    rw [saved_base] at away
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ away
  have path := dispatch (s := small) c.pc image c.live stores _ read flag
  rw [dispatch_trace (s := small) c.pc stores _ read flag] at path
  exact path.borrowed_accesses permissions

theorem forward_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ forwardTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 132) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 132; omega)
  simp only [forwardTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨code 52 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 56 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

theorem transform_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ transformTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 132) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 132; omega)
  simp only [transformTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨code 60 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 64 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 68 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 72 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 76 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

theorem inverse_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ inverseTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 132) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 132; omega)
  simp only [inverseTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  subst e
  · exact ⟨code 84 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

theorem scale_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ scaleTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 132) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 132; omega)
  simp only [scaleTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨code 88 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 92 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 96 (by decide), by simp [observedAccessEvent, straightObs], fun _ h => h.elim, fun _ h => h.elim⟩
  · exact ⟨code 100 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

theorem skip_owned {base : Word} {s : State} (c : Invocation base s)
    (sp : Word) : ∀ e ∈ skipTrace base sp, CallAccess (scope base s) (observedAccessEvent e) := by
  intro e member
  have code (offset : Nat) (fit : offset + 4 ≤ 132) (p : Word)
      (hit : (observedAccessEvent ⟨base + BitVec.ofNat 64 offset, e.nextPC, sp, sp, []⟩).reads p) :
      (scope base s).protected p := by
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 4 ∧ p = base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
      rcases hit with hit | ⟨a, hx, _⟩
      · exact hit
      · contradiction
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    refine .inl ⟨_, listed, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.fixedValid _ listed) _ (by change offset + i < 132; omega)
  simp only [skipTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  subst e
  · exact ⟨code 80 (by decide), by simp [observedAccessEvent], fun _ h => h.elim, fun _ h => h.elim⟩

abbrev Allowed (base : Word) (s : State) (events : List InstructionObservation) :=
  ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e)

structure Step {base : Word} {s : State} (env : Environment base s)
    (tick : Nat) (u : State) (events : List InstructionObservation) (out : State) : Prop where
  path : LinkedSchedule (imageAt base) env tick u events out
  access : Allowed base s events

structure Stable (base : Word) (s u : State) : Prop where
  stack : u.sp = localStack s
  live : u.status = .Running
  platform : FixedCPU s u
  saved : ∀ p, (savedArea s).Contains p → u.mem.cells p = (frameMem s 96).cells p
  fixed : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  perm : ∀ p, (scope base s).protected p → u.mem.perm p = s.mem.perm p

structure Copies (s u : State) : Prop where
  vals : u.readReg64 .x19 = s.readReg64 .x0
  count : u.readReg64 .x20 = s.readReg64 .x1
  roots : u.readReg64 .x21 = s.readReg64 .x2
  flag : u.readReg64 .x22 = s.readReg64 .x3

variable {base : Word} {s u v out : State} {tick : Nat} {env : Environment base s}
    {obs : List InstructionObservation} (c : Invocation base s)

theorem Stable.shared (h : Stable base s u) :
    ∀ p, (args s).shared p → u.mem.cells p = s.mem.cells p := by
  rintro p (t | n | f)
  · exact h.fixed _ table_listed p t
  · exact h.fixed _ order_listed p n
  · exact h.fixed _ flag_listed p f

theorem Stable.loaded (h : Stable base s u) (c : Invocation base s) :
    (imageAt base .wrapper).CodeLoaded u.mem := by
  apply Crypto.ARM64.Imported.codeLoaded_of_cells (c.code .wrapper)
  intro i hi
  have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
  exact h.fixed _ listed _ (caller_region_contains_offset _ (c.fixedValid _ listed) i hi)

theorem move (env : Environment base s) (tick : Nat)
    (path : LinkedExecution (imageAt base) u obs v) (rights : Allowed base s obs) :
    ∃ out, Step env tick u obs out ∧ CPUProjection v = CPUProjection out ∧
      SameCellsOn (scope base s).protected v.mem out.mem := by
  obtain ⟨out,run,proj,cells⟩ := path.scheduled_owned env rights tick u rfl (fun _ _ => rfl)
  exact ⟨out,⟨run,rights⟩,proj,cells⟩

theorem Stable.through (h : Stable base s u) (c : Invocation base s)
    (run : Step env tick u obs out) (proj : CPUProjection v = CPUProjection out)
    (cells : SameCellsOn (scope base s).protected v.mem out.mem) (sp : v.sp = u.sp)
    (live : v.status = u.status) (fixed : FixedCPU u v) (mem : v.mem = u.mem) :
    Stable base s out ∧ ∀ p, (args s).writable p → out.mem.cells p = u.mem.cells p := by
  rw [mem] at cells
  obtain ⟨_,stack,alive,_⟩ := project proj
  refine ⟨⟨stack.trans (sp.trans h.stack),alive.trans (live.trans h.live),
    h.platform.trans (fixed.trans (FixedCPU.of_projection proj)),?_,?_,?_,?_⟩,?_⟩
  · exact fun p hit => (cells p (.inr (.inl (c.saved_inside p hit)))).symm.trans (h.saved p hit)
  · exact fun r l p hit => (cells p (.inl ⟨_,l,hit⟩)).symm.trans (h.fixed _ l p hit)
  · exact fun p hit grant => schedule_readable run.path p hit (h.read p hit grant)
  · exact fun p hit => (schedule_permissions run.path p hit).trans (h.perm p hit)
  · exact fun p hit => (cells p (.inr (.inr hit))).symm

end Crypto.Kzg.CosetFft.ARM64
