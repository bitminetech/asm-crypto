import Proofs.KzgDomain.ARMReversalInvoke
import Proofs.KzgDomain.ARMWrapTrace

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn observedAccessEvent
  caller_outside_delta codeLoaded_of_cells caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)

structure FirstCall {base : Word} {s : State} (c : Invocation base s)
    (env : BorrowEnvironment (scope base s) (fun _ => True))
    (before roots : List InstructionObservation) (entry middle : State) : Prop where
  entered : LinkedSchedule (imageAt base) env 0 s before entry
  granted : ∀ e ∈ before, CallAccess (scope base s) (observedAccessEvent e)
  registers : CPUProjection (rootsEntry base s) = CPUProjection entry
  cells : SameCellsOn (scope base s).protected (rootsEntry base s).mem entry.mem
  root : RootsRun c env before.length entry roots middle
  firstTrace : before = rootsWrapperTrace base s.sp
  firstSteps : before.length = 10
  rootSteps : roots.length ≤ Crypto.Kzg.RootsOfUnity.ARM64.stepBound 4096

theorem Invocation.first_call {base : Word} {s : State} (c : Invocation base s)
    (env : BorrowEnvironment (scope base s) (fun _ => True)) :
    ∃ before roots entry middle, FirstCall c env before roots entry middle := by
  obtain ⟨before, count, serial, publicTrace⟩ := roots_path c.pc c.domainCode c.live c.saves
  obtain ⟨entry, scheduled, regs, memory⟩ := serial.scheduled env c.permissions 0 s rfl (fun _ _ => rfl)
  obtain ⟨middle, roots, bound, result⟩ := c.run_roots env before.length entry regs memory
  exact ⟨before, roots, entry, middle, scheduled, serial.borrowed_accesses c.permissions, regs, memory, result,
    publicTrace.trans (roots_trace_exact c.pc c.saves), count, bound⟩

theorem Invocation.fixed_held {base : Word} {s : State} (_ : Invocation base s)
    {r : Region} (listed : r ∈ fixedRegions base) {p : Word} (hit : r.Contains p) :
    (scope base s).protected p := .inl ⟨r, listed, hit⟩

theorem Invocation.fixed_noRootWrite {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ fixedRegions base) {p : Word} (hit : r.Contains p) :
    ¬(rootsScope base s).exclusive p := by
  rintro (stack | output)
  · exact c.stackFixed r listed p ⟨c.root_stack_inside p stack, hit⟩
  · exact c.tableFixed r listed p ⟨c.roots_table ▸ output, hit⟩

theorem Invocation.entry_fixed {base : Word} {s : State} (c : Invocation base s)
    {r : Region} (listed : r ∈ fixedRegions base) {p : Word} (hit : r.Contains p) :
    (rootsEntry base s).mem.cells p = s.mem.cells p := by
  rw [(roots_entry_registers base s).2.2.2.2.2.2.2, frameMem]
  have outside : ¬(savedArea s).Contains p := fun inside => c.stackFixed r listed p ⟨c.saved_inside p inside, hit⟩
  have away := caller_outside_delta _ c.saved_valid p outside
  rw [saved_base] at away
  exact writeWords_outside _ _ _ _ _ away

theorem FirstCall.fixed {base : Word} {s entry middle : State} {c : Invocation base s}
    {env : BorrowEnvironment (scope base s) (fun _ => True)} {before roots : List InstructionObservation}
    (done : FirstCall c env before roots entry middle) {r : Region}
    (listed : r ∈ fixedRegions base) {p : Word} (hit : r.Contains p) :
    middle.mem.cells p = s.mem.cells p := by
  have held := c.fixed_held listed hit
  exact (done.root.keeps p held (c.fixed_noRootWrite listed hit)).trans
    ((done.cells p held).symm.trans (c.entry_fixed listed hit))

theorem FirstCall.full_prefix {base : Word} {s entry middle : State} {c : Invocation base s}
    {env : BorrowEnvironment (scope base s) (fun _ => True)} {before roots : List InstructionObservation}
    (done : FirstCall c env before roots entry middle) :
    LinkedSchedule (imageAt base) env 0 s (before ++ roots) middle :=
  schedule_append done.entered (by simpa using done.root.ran)

theorem FirstCall.before_reversal {base : Word} {s entry middle : State} {c : Invocation base s}
    {env : BorrowEnvironment (scope base s) (fun _ => True)} {before roots : List InstructionObservation}
    (done : FirstCall c env before roots entry middle) : BeforeReversal base s middle := by
  have args := roots_entry_registers base s
  have result := done.root.result
  refine ⟨result.returns.trans args.2.2.2.2.2.1, result.running, result.abi.stack.trans args.2.1, ?_,
    fun _ hit => done.fixed c.reversal_region hit, ?_, ?_⟩
  · exact (result.abi.x18_to_x30 ⟨19, by decide⟩ (by decide)).trans args.2.2.2.2.1
  · intro p hit
    exact schedule_readable done.full_prefix p (.inr (.inr hit)) (c.tableRead p hit)
  · intro p hit
    have keep := schedule_permissions done.full_prefix p (.inr (.inr hit))
    simpa [Memory.canWrite, Memory.allPerm, keep] using c.tableWrite p hit

theorem FirstCall.wrapper_code {base : Word} {s entry middle : State} {c : Invocation base s}
    {env : BorrowEnvironment (scope base s) (fun _ => True)} {before roots : List InstructionObservation}
    (done : FirstCall c env before roots entry middle) :
    (imageAt base .domain).CodeLoaded middle.mem := by
  apply codeLoaded_of_cells c.domainCode
  intro i inside
  have region : (⟨(imageAt base .domain).base, (imageAt base .domain).code.length⟩ : Region) = codeRegion base := rfl
  have valid := c.fixedValid (codeRegion base) List.mem_cons_self
  have hit := caller_region_contains_offset _ (region.symm ▸ valid) i inside
  rw [region] at hit
  exact done.fixed List.mem_cons_self hit

end Crypto.Kzg.Domain.ARM64
