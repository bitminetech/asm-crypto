import Proofs.KzgEvalToCoeff.ARMTrace
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.KzgDomain.Qualified.ARMFrame

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.EvalToCoeff.ARM64

open Arm64 (State)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_readable schedule_writable)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent projection_read64 caller_region_contains_offset caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_write restore_linked_path)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.Kzg.RootsOfUnity (element element_contains element_valid Prefix)
open Crypto.Kzg.RootsOfUnity.Qualified.ARM64 (platformRegister stepBound)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

abbrev Environment (base : Word) (s : State) :=
  BorrowEnvironment (scope base s) (fun _ => True)

def rootScope (base : Word) (s : State) :=
  Crypto.Kzg.RootsOfUnity.Qualified.ARM64.scope (rootsBase base) (rootsEntry base s) 4096

theorem Invocation.rootShare {base : Word} {s : State} (c : Invocation base s) :
    ∀ p, (rootScope base s).shared p → (scope base s).shared p := by
  rintro p ⟨r, listed, hit⟩
  exact ⟨r, c.root_fixed listed, hit⟩

theorem Invocation.rootUse {base : Word} {s : State} (c : Invocation base s) :
    ∀ p, (rootScope base s).exclusive p → (scope base s).exclusive p := by
  rintro p (stack | dest)
  · exact .inl (c.root_stack_inside (roots_entry_registers base s).2.1 p stack)
  · exact .inr (.inl (c.root_output_area ▸ dest))

theorem widen_access {parent child : BorrowScope} {e : AccessEvent}
    (share : ∀ p, child.shared p → parent.shared p) (use : ∀ p, child.exclusive p → parent.exclusive p)
    (access : CallAccess child e) : CallAccess parent e :=
  ⟨fun p read => (access.1 p read).elim (fun h => .inl (share p h)) (fun h => .inr (use p h)),
    fun p write => use p (access.2.1 p write), access.2.2.1, access.2.2.2⟩

theorem lift_path {I J : Type} {source : I → Arm64.Program} {dest : J → Arm64.Program}
    (lift : I → J) (same : ∀ i, source i = dest (lift i))
    {s out : State} {events : List InstructionObservation} (path : LinkedExecution source s events out) :
    LinkedExecution dest s events out := by
  induction path with
  | nil s live => exact .nil s live
  | @step before after op tag rest allowed live site fetched path ih =>
    rw [same tag] at site fetched
    exact .step (routine := lift tag) allowed live site fetched ih

private theorem Invocation.wrapper_owned {base : Word} {s : State} (c : Invocation base s) :
    ∀ e ∈ rootsWrapperTrace base s.sp, CallAccess (scope base s) (observedAccessEvent e) := by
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
  obtain ⟨events, _, path, trace⟩ := roots_path (s := small) c.pc image c.live stores
  have exactTrace := roots_trace_exact (s := small) c.pc stores
  rw [trace.trans exactTrace] at path
  exact path.borrowed_accesses permissions

structure FirstCall {base : Word} {s : State} (c : Invocation base s) (env : Environment base s)
    (events : List InstructionObservation) (out : State) : Prop where
  scheduled : LinkedSchedule (imageAt base) env 0 s events out
  trace : events = rootsWrapperTrace base s.sp
  cpu : CPUProjection (rootsEntry base s) = CPUProjection out
  cells : SameCellsOn (scope base s).protected (rootsEntry base s).mem out.mem
  accesses : ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e)

theorem Invocation.first_call {base : Word} {s : State} (c : Invocation base s) (env : Environment base s) :
    ∃ out events, FirstCall c env events out := by
  obtain ⟨events, _, path, trace⟩ := roots_path c.pc (c.code .wrapper) c.live c.saves
  have seen := trace.trans (roots_trace_exact c.pc c.saves)
  have owned : ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e) :=
    seen.symm ▸ c.wrapper_owned
  change LinkedExecution (imageAt base) s events (rootsEntry base s) at path
  obtain ⟨out, run, cpu, cells⟩ := path.scheduled_owned env owned 0 s rfl (fun _ _ => rfl)
  exact ⟨out, events, run, seen, cpu, cells, owned⟩

structure RootsRun {base : Word} {s start : State} (c : Invocation base s)
    (env : Environment base s) (tick : Nat) (events : List InstructionObservation) (out : State) : Prop where
  scheduled : LinkedSchedule (imageAt base) env tick start events out
  serial : ∃ final, LinkedExecution (Crypto.Kzg.RootsOfUnity.Qualified.ARM64.imageAt (rootsBase base))
     (rootsEntry base s) events final ∧ final.pc = base + 52#64
  bound : events.length ≤ stepBound 4096
  pc : out.pc = base + 52#64
  stack : out.sp = localStack s
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) =
    (rootsEntry base s).readReg64 (savedRegister i.val)
  platform : RegisterFrame platformRegister (rootsEntry base s) out
  tablePrefix : Prefix out.mem (s.readReg64 .x1) 4096 4096
  cells : ∀ p, (scope base s).protected p → ¬(rootScope base s).exclusive p →
    out.mem.cells p = (rootsEntry base s).mem.cells p
  accesses : ∀ e ∈ events, CallAccess (rootScope base s) (observedAccessEvent e)
  readTable : ∀ p, (table s).Contains p → out.mem.canRead p 1 = true
  writeTable : ∀ p, (table s).Contains p → out.mem.canWrite p 1 = true

set_option maxHeartbeats 4500000 in
theorem Invocation.run_roots {base : Word} {s start : State} (c : Invocation base s)
    (env : Environment base s) (tick : Nat)
    (projection : CPUProjection (rootsEntry base s) = CPUProjection start)
    (cells : SameCellsOn (scope base s).protected (rootsEntry base s).mem start.mem) :
    ∃ out events, RootsRun (start := start) c env tick events out := by
  let admitted := c.native_roots.borrowed
  obtain ⟨smallOut, events, smallRun, bound, pc, sp, live, _, saves, table, _⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.serial admitted
  obtain ⟨serialOut, raw, same, frame⟩ := restore_linked_path smallRun (rootsEntry base s) rfl
  obtain ⟨regs, vectors, flags, thread⟩ := Crypto.Kzg.RootsOfUnity.Qualified.ARM64.path_preserves_platform raw
  have allowed : ∀ e ∈ events, CallAccess (rootScope base s) (observedAccessEvent e) :=
    smallRun.borrowed_accesses admitted.permissions
  have wide : ∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e) :=
    fun e hit => widen_access c.rootShare c.rootUse (allowed e hit)
  have path := lift_path (dest := imageAt base) Code.roots (fun _ => rfl) raw
  obtain ⟨out, run, cpu, final⟩ := path.scheduled_owned env wide tick start projection cells
  have read (r : Arm64.Reg) : out.readReg64 r = serialOut.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun st => st.readReg64 r) cpu).symm
  have rootEntry := roots_entry_registers base s
  have endPC : serialOut.pc = base + 52#64 := by
    rw [same] at pc
    exact pc.trans rootEntry.2.2.2.2.2.1
  refine ⟨out, events, run, ⟨serialOut, raw, endPC⟩, bound, (congrArg State.pc cpu).symm.trans endPC,
    ?_, ?_, ?_, ?_, ?_, ?_, allowed, ?_, ?_⟩
  · rw [same] at sp
    exact (congrArg State.sp cpu).symm.trans (sp.trans rootEntry.2.1)
  · rw [same] at live
    exact (congrArg State.status cpu).symm.trans live
  · intro i
    have saved := saves i
    rw [same] at saved
    exact (read _).trans saved
  · exact ⟨fun i h => (read _).trans (regs i h),
      (congrArg State.vregs cpu).symm.trans vectors,
      (congrArg State.fpsr cpu).symm.trans flags,
      (congrArg State.tpidrEl0 cpu).symm.trans thread⟩
  · intro i hit
    have h := table i hit
    rw [same] at h
    change (readLimbs (restrictMem (rootScope base s) serialOut.mem)
      (element ((rootsEntry base s).readReg64 .x1) i).base).value = _ at h
    rw [rootEntry.2.2.2.1] at h
    simp only [readLimbs, Crypto.P256.ModAdd.RISCV64.readLimbs, Crypto.P256.ModAdd.RISCV64.wordAt,
      restricted_read64] at h
    have equal := block_read_same (element (s.readReg64 .x1) i)
      (element_valid c.tableValid hit) (by rfl) (fun p inside =>
        (final p (.inr (.inr (.inl (element_contains c.tableValid hit inside))))).symm)
    exact (congrArg Crypto.P256.ModAdd.Words.value equal).trans h
  · intro p held outside
    exact (final p held).symm.trans (frame p outside)

  · intro p hit
    have held : (scope base s).protected p := .inr (.inr (.inl hit))
    have agree := (cells p held).symm.trans
      (c.root_window_cell (fun save => c.stackTable p ⟨c.saved_inside p save, hit⟩))
    apply schedule_readable run p held
    rw [Crypto.ARM64.Imported.canRead_cells_eq start.mem s.mem p 1 (fun i fit => by
      have zero : i = 0 := by omega
      simpa [zero] using agree)]
    exact c.tableRead p hit
  · intro p hit
    have held : (scope base s).protected p := .inr (.inr (.inl hit))
    have agree := (cells p held).symm.trans
      (c.root_window_cell (fun save => c.stackTable p ⟨c.saved_inside p save, hit⟩))
    rw [schedule_writable run p held]
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, agree] using c.tableWrite p hit

end Crypto.Kzg.EvalToCoeff.ARM64
