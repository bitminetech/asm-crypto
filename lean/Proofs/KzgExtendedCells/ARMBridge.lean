import Proofs.KzgDomain.Qualified.ARMFrame
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.KzgExtendedCells.ARMRootPair
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.ExtendedCells.ARM64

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

structure Preserved (s : State) (m t : Arm64.Memory) : Prop where
  polyEq : ∀ p, (poly s).Contains p → t.cells p = m.cells p
  tableEq : ∀ p, (table s).Contains p → t.cells p = m.cells p
  outputEq : ∀ p, (output s).Contains p → t.cells p = m.cells p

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

variable {base : Word} {s u v out : State} {tick : Nat} {env : Environment base s}
    {obs : List InstructionObservation} (c : Invocation base s)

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
    Stable base s out ∧ Preserved s u.mem out.mem := by
  rw [mem] at cells
  obtain ⟨_,stack,alive,_⟩ := project proj
  refine ⟨⟨stack.trans (sp.trans h.stack),alive.trans (live.trans h.live),
    h.platform.trans (fixed.trans (FixedCPU.of_projection proj)),?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact fun p hit => (cells p (.inr (.inl (c.saved_inside p hit)))).symm.trans (h.saved p hit)
  · exact fun r l p hit => (cells p (.inl ⟨_,l,hit⟩)).symm.trans (h.fixed _ l p hit)
  · exact fun p hit grant => schedule_readable run.path p hit (h.read p hit grant)
  · exact fun p hit => (schedule_permissions run.path p hit).trans (h.perm p hit)
  · exact fun p hit => (cells p (.inr (.inr (.inr (.inl hit))))).symm
  · exact fun p hit => (cells p (.inr (.inr (.inl hit)))).symm
  · exact fun p hit => (cells p (.inr (.inr (.inr (.inr hit))))).symm

end Crypto.Kzg.ExtendedCells.ARM64
