import Proofs.BlsG1AddSelect.ARMSerial
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsG1AddSelect.BorrowView

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddSelect.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Add.ARM64 (loopSetup materialize poolLoad predicateCode selectionIteration
  selectorEntryCode selectorReturnCode)
open Crypto.BlsG1Add.Standard.ARM64 hiding Invocation scopeAt
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsG1Double.ARM64 (protectedRegister)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (local_interleaving)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells ScopedPermissions)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_pc view_live code_view
  restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64 restricted_scope)

/-- The exact writable windows within the declared workspace. The leaf has no stack footprint. -/
def callerScope (base : Word) (s : State) : BorrowScope where
  shared p := (scopeAt base s).protected p
  exclusive p := (pointRegion (layout s).out).Contains p ∨ (layout s).infinity.Contains p

/-- The 144-byte workspace gap has no read or write access in the transcript. -/
def accessScope (base : Word) (s : State) : BorrowScope where
  shared p := (scopeAt base s).shared p ∨ (layout s).workHead.Contains p
  exclusive := (callerScope base s).exclusive

private theorem access_protected {base : Word} {s : State} {p : Word}
    (r : Resources (layout s)) (held : (accessScope base s).protected p) :
    (callerScope base s).protected p := by
  rcases held with (shared | head) | exclusive
  · exact .inl (.inl shared)
  · exact .inl (.inr (slice_inside _ 0 432 r.workspace (by change _ ≤ 720; decide) (by decide) p head))
  · exact .inr exclusive

private theorem access_owned {base : Word} {s : State} {event : AccessEvent}
    (r : Resources (layout s)) (rights : CallAccess (accessScope base s) event) :
    CallAccess (callerScope base s) event :=
  ⟨fun p hit => access_protected r (rights.1 p hit),rights.2⟩

private theorem protected_iff {base : Word} {s : State} {p : Word} (r : Resources (layout s)) :
    (callerScope base s).protected p ↔ (scopeAt base s).protected p := by
  refine ⟨fun h => h.elim id ?_, Or.inl⟩
  rintro (out | infinity)
  · exact .inr (r.out_inside p out)
  · exact .inr (infinity_inside r p infinity)

/-- Native caller state with ambient permissions and the selector's borrowed resources. -/
structure Call (base : Word) where
  cpu : State
  pc : cpu.pc = selectorBase base
  live : cpu.status = .Running
  code : (Image.selector.program base).CodeLoaded cpu.mem
  resources : Resources (layout cpu)
  codeValid : (imageRegion base .selector).Valid
  poolValid : (onePool base).Valid
  poolApart : (layout cpu).workspace.Disjoint (onePool base)
  outPool : (pointRegion (layout cpu).out).Disjoint (onePool base)
  workCode : (layout cpu).workspace.Disjoint (imageRegion base .selector)
  outCode : (pointRegion (layout cpu).out).Disjoint (imageRegion base .selector)
  aligned : cpu.spAligned = true
  returnAlignment : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAlignment : ∀ side, ((layout cpu).input side).toNat % 8 = 0
  outAlignment : (layout cpu).out.toNat % 8 = 0
  workAlignment : (layout cpu).work.toNat % 8 = 0
  readInput : ∀ side p, (pointRegion ((layout cpu).input side)).Contains p → cpu.mem.canRead p 1 = true
  readHead : ∀ p, (layout cpu).workHead.Contains p → cpu.mem.canRead p 1 = true
  readEnd : ∀ p, (layout cpu).workEnd.Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (onePool base).Contains p → cpu.mem.canRead p 1 = true
  writeInfinity : ∀ p, (layout cpu).infinity.Contains p → cpu.mem.canWrite p 1 = true
  writeOut : ∀ p, (pointRegion (layout cpu).out).Contains p → cpu.mem.canWrite p 1 = true
  one : (readWords cpu.mem (onePool base).base).value = 2^384 % modulus
  workspace : Workspace (layout cpu) cpu.mem

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (callerScope base c.cpu) (fun _ => True)

private theorem code_held {base : Word} (c : Call base) (i : Nat)
    (hi : i < (Image.selector.program base).code.length) :
    (accessScope base c.cpu).protected ((Image.selector.program base).base + BitVec.ofNat 64 i) := by
  apply Or.inl
  apply Or.inl
  apply Or.inl
  exact caller_region_contains_offset _ c.codeValid i hi

private theorem layout_view (sc : BorrowScope) (s : State) : layout (view sc s) = layout s := rfl

private theorem scope_view (base : Word) (sc : BorrowScope) (s : State) : scopeAt base (view sc s) = scopeAt base s := rfl

private noncomputable def clipped {base : Word} (c : Call base) : Invocation base := by
  let sc := accessScope base c.cpu
  refine {
    cpu := view sc c.cpu, pc := c.pc, live := c.live, code := code_view c.code (code_held c),
    resources := c.resources, codeValid := c.codeValid, poolValid := c.poolValid, poolApart := c.poolApart,
    outPool := c.outPool, workCode := c.workCode, outCode := c.outCode, aligned := c.aligned,
    returnAlignment := c.returnAlignment, inputAlignment := c.inputAlignment, outAlignment := c.outAlignment,
    workAlignment := c.workAlignment, readInput := ?_, readHead := ?_, readEnd := ?_, readPool := ?_,
    writeInfinity := ?_, writeOut := ?_, one := ?_, permissions := ?_, workspace := c.workspace.restrict sc }
  · intro side p hit
    exact restrict_byte_read (.inl (.inl (.inr (.inr ⟨side,hit⟩)))) (c.readInput side p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inr hit)) (c.readHead p hit)
  · intro p hit
    exact restrict_byte_read (.inr (.inl hit)) (c.readEnd p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inl (.inr (.inl hit)))) (c.readPool p hit)
  · intro p hit
    exact restrict_byte_write (.inr hit) (c.writeInfinity p hit)
  · intro p hit
    exact restrict_byte_write (.inl hit) (c.writeOut p hit)
  · simpa only [readWords,view_mem,restricted_read64] using c.one
  · rw [scope_view]
    have g := restricted_scope sc c.cpu.mem
    refine ⟨fun _ h => (protected_iff c.resources).mp (access_protected c.resources (g.read _ h)),
      fun _ h => (protected_iff c.resources).mp (access_protected c.resources (g.exec _ h)),?_⟩
    intro p h
    exact (g.write p h).elim (c.resources.out_inside p) (infinity_inside c.resources p)

structure Result {base : Word} (c : Call base) (out : State) : Prop where
  value : pointValue out.mem (layout c.cpu).out = (reference (firstPoint c.cpu) (secondPoint c.cpu)).1
  infinity : pointValue out.mem (layout c.cpu).work = (reference (firstPoint c.cpu) (secondPoint c.cpu)).2
  sp : out.sp = c.cpu.sp
  ret : out.pc = c.cpu.readReg64 .lr
  status : out.readReg64 .x0 = 0#64
  live : out.status = .Running
  regs : ∀ r : BitVec 5, 18 ≤ r.toNat → out.readReg64 (.gpr r) = c.cpu.readReg64 (.gpr r)
  platform : out.vregs = c.cpu.vregs ∧ out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  frame : ∀ p, (callerScope base c.cpu).protected p → ¬(callerScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem event_length (code : List Arm64.Instr) (s : State) :
    (decodedEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons _ rest ih => simp only [decodedEvents, List.length_cons, ih]

private theorem loop_count (s : State) (n : Nat) :
    (loopTrace s n).length = n * selectionIteration.length := by
  induction n with
  | zero => rfl
  | succ k ih => rw [loopTrace, List.length_append, event_length, ih, Nat.succ_mul]

def stepsBound : Nat :=
  selectorEntryCode.length + predicateCode.length + poolLoad.length + materialize.length + loopSetup.length +
    9 * selectionIteration.length + selectorReturnCode.length

theorem serial_count {base : Word} {s : State} {events : List InstructionObservation}
    (record : Transcript base s events) : events.length = stepsBound := by
  obtain ⟨_,suffix,rfl⟩ := record.body
  obtain ⟨_, _, _, prep, control, tail, rfl⟩ := suffix.stages
  obtain ⟨_, _, _, _, scan, pool, fill, setup, rfl⟩ := prep.stages
  simp only [List.length_append, scan.event_count, pool.event_count, fill.event_count,
    setup.event_count, control, loop_count, tail, event_length, stepsBound]
  omega

private theorem call_projection (s : Arm64.State) (d : Word) :
    CPUProjection (execute (.bl d) s) = execute (.bl d) (CPUProjection s) := by
  cases s
  rfl

private theorem operation_interleaves {op : Arm64.Instr} (admitted : Crypto.ARM64.Linked.Operation op) (protectedRegion : Word → Prop)
    (s t : Arm64.State) (cpu : CPUProjection s = CPUProjection t) (memory : SameCellsOn protectedRegion s.mem t.mem)
    (accesses : ProtectedAccesses protectedRegion op s) (live : (execute op s).status = .Running) :
    CPUProjection (execute op s) = CPUProjection (execute op t) ∧
      SameCellsOn protectedRegion (execute op s).mem (execute op t).mem ∧
      GlobalTail (execute op t) = GlobalTail t := by
  cases admitted with
  | localStep allowed => exact local_interleaving protectedRegion _ allowed s t cpu memory accesses live
  | call d =>
    refine ⟨?_, memory, rfl⟩
    rw [call_projection, call_projection, cpu]
  | pure effects =>
    refine ⟨?_, ?_, effects.keepsPlatform t⟩
    · rw [effects.projects, effects.projects, cpu]
    · rwa [effects.keepsMemory, effects.keepsMemory]

private theorem schedule_owned {Routine : Type} {imageAt : Routine → Arm64.Program} {s out : Arm64.State} {obs : List InstructionObservation}
    (run : Crypto.ARM64.Linked.LinkedExecution imageAt s obs out) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (rights : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ actualOut, Crypto.ARM64.Linked.LinkedSchedule imageAt env tick actual obs actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem := by
  induction run generalizing tick actual with
  | nil _ _ => exact ⟨actual, .nil tick actual, cpu, cells⟩
  | @step s out op routine obs allowed running site fetched rest ih =>
    let advanced := env.advance tick actual
    have access := rights _ (List.mem_cons_self ..)
    have advancedCPU : CPUProjection s = CPUProjection advanced := cpu.trans (env.cpu tick actual).symm
    have advancedCells : SameCellsOn scope.protected s.mem advanced.mem := fun p h =>
      (cells p h).trans (env.cells tick actual trivial p h)
    have pc : advanced.pc = s.pc := (congrArg Arm64.State.pc advancedCPU).symm
    have nextFetch : (imageAt routine).fetchMem advanced.mem advanced.pc = some op := by
      apply fetch_same_cells (s := s) (t := advanced) pc fetched
      intro j
      exact (advancedCells _ (access.1 _ (.inl ⟨j.val, j.isLt, rfl⟩))).symm
    have protect : ProtectedAccesses scope.protected op s := by
      intro a present j hj
      cases write : a.write
      · exact access.1 _ (.inr ⟨a, present, write, j, hj, rfl⟩)
      · exact .inr (access.2.1 _ ⟨a, present, write, j, hj, rfl⟩)
    obtain ⟨afterCPU, afterMem, globals⟩ :=
      operation_interleaves allowed scope.protected s advanced advancedCPU advancedCells protect rest.first_running
    have nextRunning : advanced.status = .Running := (congrArg Arm64.State.status advancedCPU).symm.trans running
    have observations := observation_of_cpu_projections op s advanced advancedCPU afterCPU
    have safe := borrow_accesses_race_free _ _ _ access (env.accesses tick actual trivial)
    rw [observations] at safe
    obtain ⟨result, later, regs, memory⟩ := ih (fun e he => rights e (List.mem_cons_of_mem _ he)) (tick + 1) _ afterCPU afterMem
    rw [observations]
    exact ⟨result, .step allowed nextRunning (by rwa [pc]) nextFetch globals safe later, regs, memory⟩

/-- Execution in the full caller state and its exact serial frame. -/
private def Scheduled {base : Word} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧
    (∀ e ∈ events, CallAccess (accessScope base c.cpu) (observedAccessEvent e)) ∧
    ∃ serialOut, FamilyPath base c.cpu events serialOut ∧
      ∀ p, ¬(callerScope base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p

private theorem run_call {base : Word} (c : Call base) (env : c.Environment) :
    ∃ out events, Transcript base (clipped c).cpu events ∧ Scheduled c env events out ∧
      Result c out ∧ ∀ e ∈ events, CallAccess (callerScope base c.cpu) (observedAccessEvent e) := by
  let small := clipped c
  let sc := accessScope base c.cpu
  have seen : small.cpu = view sc c.cpu := rfl
  obtain ⟨smallOut, events, path, transcript, result⟩ := serial small
  have g := restricted_scope sc c.cpu.mem
  have clippedRights : ScopedPermissions sc small.cpu.mem := ⟨g.read,g.exec,g.write⟩
  have exactAccess := path.borrowed_accesses clippedRights
  have rights (e) (he : e ∈ events) := access_owned c.resources (exactAccess e he)
  obtain ⟨serialOut,serialPath,endpoint,frame⟩ := restore_linked_path path c.cpu seen
  obtain ⟨out, schedule, cpu, mem⟩ := schedule_owned serialPath env rights 0 c.cpu rfl (fun _ _ => rfl)
  have read (reg : Arm64.Reg) : out.readReg64 reg = serialOut.readReg64 reg := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 reg) cpu).symm
  have output := point_agrees serialOut.mem out.mem _ c.resources.out (fun p hit => mem p (.inr (.inl hit)))
  have scratch := point_agrees serialOut.mem out.mem _ (infinity_valid c.resources) (fun p hit => mem p (.inr (.inr hit)))
  have platform := family_platform serialPath
  have value := result.value
  have infinity := result.infinity
  rw [seen,endpoint] at value infinity
  simp only [firstPoint,secondPoint,layout_view,view_mem,readPoint_view,pointValue_view] at value infinity
  have sp := result.sp
  have ret := result.ret
  have status := result.status
  have live := result.live
  have saved := result.regs
  rw [seen,endpoint] at sp ret saved
  rw [endpoint] at status live
  refine ⟨out,events,transcript,⟨schedule,exactAccess,serialOut,serialPath,frame⟩,⟨output.symm.trans value,scratch.symm.trans infinity,
    (congrArg State.sp cpu).symm.trans sp,(congrArg State.pc cpu).symm.trans ret,
    (read .x0).trans status,(congrArg State.status cpu).symm.trans live,fun r hr => (read _).trans (saved r hr),
    ⟨(congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩,
    fun p held outside => (mem p held).symm.trans (frame p outside)⟩,rights⟩

structure SamePublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  first : s.readReg64 .x0 = t.readReg64 .x0
  second : s.readReg64 .x1 = t.readReg64 .x1
  work : s.readReg64 .x2 = t.readReg64 .x2
  ret : s.readReg64 .lr = t.readReg64 .lr

private theorem paired {base : Word} {s t : State} {e f : List InstructionObservation}
    (same : SamePublic s t) (a : Transcript base s e) (b : Transcript base t f) : e = f := by
  obtain ⟨_,left,rfl⟩ := a.body
  obtain ⟨_,right,rfl⟩ := b.body
  have sa := selector_entry s
  have sb := selector_entry t
  have later : SelectorPublic (selectorBody s) (selectorBody t) :=
    ⟨sa.pc.trans ((congrArg (·+8#64) same.pc).trans sb.pc.symm),sa.sp.trans (same.sp.trans sb.sp.symm),
      sa.first.trans (same.first.trans sb.first.symm),sa.second.trans (same.second.trans sb.second.symm),
      sa.dst.trans ((congrArg (·+576#64) same.work).trans sb.dst.symm),sa.work.trans (same.work.trans sb.work.symm),
      sa.link.trans (same.ret.trans sb.link.symm)⟩
  rw [selector_entry_public same.pc same.sp,selector_public later left right]

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun c => callerScope _ c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => stepsBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g1_add_select

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, transcript, schedule, result, grants⟩ := run_call c env
    exact ⟨out,events,schedule,(serial_count transcript).le,result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ grants e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA,e,traceA,runA,_,_⟩ := run_call a envA
    obtain ⟨outB,f,traceB,runB,_,_⟩ := run_call b envB
    change SamePublic a.cpu b.cpu at same
    have sameClipped : SamePublic (clipped a).cpu (clipped b).cpu :=
      ⟨same.pc,same.sp,same.first,same.second,same.work,same.ret⟩
    rw [← paired sameClipped traceA traceB] at runB
    exact ⟨outA,outB,e,_,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g1_add_select

end Crypto.BlsG1AddSelect.ARM64
