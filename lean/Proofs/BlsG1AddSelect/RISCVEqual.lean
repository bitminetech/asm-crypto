import Proofs.BlsG1AddSelect.RISCVOutput
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsG1AddSelect.BorrowView
import Proofs.BlsFp6Mul.RISCVViewReplay

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddSelect.RISCV64

open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsG1Add (riscvSelectInstructions)
open Crypto.BlsG1Add.RISCV64 (iterationCode selector_sail)
open Crypto.BlsG1Add.Standard.RISCV64 hiding Invocation layout scopeAt Path firstPoint secondPoint
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (PublicFlow)

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_scope
  restricted_read restricted_write restricted_exec restricted_read8 restricted_read64 restore_replay)

/-- The exact writable windows within the declared workspace. The leaf has no stack footprint. -/
def callerScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (scopeAt base s).protected p
  exclusive p := (pointRegion (layout s).out).Contains p ∨ (layout s).infinity.Contains p

/-- The 144-byte workspace gap has no read or write access in the transcript. -/
def accessScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (scopeAt base s).shared p ∨ (layout s).workHead.Contains p
  exclusive := (callerScope base s).exclusive

private theorem access_protected {base : Addr} {s : CPU} {p : Addr}
    (r : Resources (layout s)) (held : (accessScope base s).protected p) :
    (callerScope base s).protected p := by
  rcases held with (shared | head) | exclusive
  · exact .inl (.inl shared)
  · exact .inl (.inr (slice_inside _ 0 432 r.workspace (by change _ ≤ 720; decide) (by decide) p head))
  · exact .inr exclusive

private theorem access_owned {base : Addr} {s : CPU} {event : AccessEvent}
    (r : Resources (layout s)) (rights : CallAccess (accessScope base s) event) :
    CallAccess (callerScope base s) event :=
  ⟨fun p hit => access_protected r (rights.1 p hit),rights.2⟩

private theorem protected_iff {base : Addr} {s : CPU} {p : Addr} (r : Resources (layout s)) :
    (callerScope base s).protected p ↔ (scopeAt base s).protected p := by
  refine ⟨fun h => h.elim id ?_, Or.inl⟩
  rintro (out | infinity)
  · exact .inr (r.out_inside p out)
  · exact .inr (infinity_inside r p infinity)

/-- Native caller state with ambient permissions and the selector's borrowed resources. -/
structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placement : Placement base cpu
  codeValid : (code base).Valid
  poolValid : (pool base).Valid
  resources : Resources (layout cpu)
  workPool : (layout cpu).workspace.Disjoint (pool base)
  outPool : (pointRegion (layout cpu).out).Disjoint (pool base)
  workCode : (layout cpu).workspace.Disjoint (code base)
  outCode : (pointRegion (layout cpu).out).Disjoint (code base)
  stackAlignment : (cpu.reg 2).toNat % 16 = 0
  returnAlignment : (cpu.reg 1).toNat % 2 = 0
  inputAlignment : ∀ side, ((layout cpu).input side).toNat % 8 = 0
  outAlignment : (layout cpu).out.toNat % 8 = 0
  workAlignment : (layout cpu).work.toNat % 8 = 0
  readInput : ∀ side, ReadWindow (pointRegion ((layout cpu).input side)) cpu.mem
  readHead : ReadWindow (layout cpu).workHead cpu.mem
  readEnd : ReadWindow (layout cpu).workEnd cpu.mem
  readPool : ReadWindow (pool base) cpu.mem
  writeInfinity : WriteWindow (layout cpu).infinity cpu.mem
  writeOut : WriteWindow (pointRegion (layout cpu).out) cpu.mem
  one : (readWords cpu.mem (pool base).base).value = 2^384 % modulus
  workspace : Workspace (layout cpu) cpu.mem

private theorem code_held {base : Addr} (c : Call base) (i : Nat)
    (hi : i < byteLength riscvSelectInstructions+2) :
    (accessScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  .inl (.inl (.inl (caller_region_contains_offset _ c.codeValid i hi)))

private theorem clip_read {sc : BorrowScope} {m : Arm64.Memory} {r : Region}
    (valid : r.Valid) (held : ∀ p, r.Contains p → sc.protected p) (g : ReadWindow r m) :
    ReadWindow r (restrictMem sc m) := by
  intro i aligned fits
  have same : (restrictMem sc m).canRead (r.base+BitVec.ofNat 64 i) 8 =
      m.canRead (r.base+BitVec.ofNat 64 i) 8 := by
    apply restricted_read
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact held _ (caller_region_contains_offset _ valid _ (by omega))
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, same] using g i aligned fits

private theorem clip_write {sc : BorrowScope} {m : Arm64.Memory} {r : Region}
    (valid : r.Valid) (held : ∀ p, r.Contains p → sc.exclusive p) (g : WriteWindow r m) :
    WriteWindow r (restrictMem sc m) := by
  intro i aligned fits
  have same : (restrictMem sc m).canWrite (r.base+BitVec.ofNat 64 i) 8 =
      m.canWrite (r.base+BitVec.ofNat 64 i) 8 := by
    apply restricted_write
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact held _ (caller_region_contains_offset _ valid _ (by omega))
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, same] using g i aligned fits

private theorem layout_view (sc : BorrowScope) (s : CPU) : layout (view sc s) = layout s := rfl

private theorem scope_view (base : Addr) (sc : BorrowScope) (s : CPU) : scopeAt base (view sc s) = scopeAt base s := rfl

private noncomputable def clipped {base : Addr} (c : Call base) : Invocation base := by
  let sc := accessScope base c.cpu
  refine {
    cpu := view sc c.cpu, pc := c.pc, placement := ?_, codeValid := c.codeValid, poolValid := c.poolValid,
    resources := c.resources, workPool := c.workPool, outPool := c.outPool, workCode := c.workCode,
    outCode := c.outCode, stackAlignment := c.stackAlignment, returnAlignment := c.returnAlignment,
    inputAlignment := c.inputAlignment, outAlignment := c.outAlignment, workAlignment := c.workAlignment,
    readInput := ?_, readHead := ?_, readEnd := ?_, readPool := ?_, writeInfinity := ?_, writeOut := ?_,
    one := ?_, permissions := ?_, workspace := c.workspace.restrict sc }
  · refine ⟨?_, (restricted_exec (code_held c)).trans c.placement.exec, c.placement.even⟩
    intro i hi
    change UInt8.ofBitVec ((restrictMem sc c.cpu.mem).read8 (base + BitVec.ofNat 64 i)) = _
    rw [restricted_read8]
    exact c.placement.image i hi
  · intro side
    exact clip_read (c.resources.inputs side) (fun _ hit => .inl (.inl (.inr (.inr ⟨side,hit⟩)))) (c.readInput side)
  · have fits : 0+432 ≤ (layout c.cpu).workspace.bytes := by change _ ≤ 720; decide
    exact clip_read (slice_valid _ _ _ c.resources.workspace fits (by decide))
      (fun _ hit => .inl (.inr hit)) c.readHead
  · have fits : 576+144 ≤ (layout c.cpu).workspace.bytes := by change _ ≤ 720; decide
    exact clip_read (slice_valid _ _ _ c.resources.workspace fits (by decide))
      (fun _ hit => .inr (.inl hit)) c.readEnd
  · exact clip_read c.poolValid (fun _ hit => .inl (.inl (.inr (.inl hit)))) c.readPool
  · exact clip_write (infinity_valid c.resources) (fun _ hit => .inr hit) c.writeInfinity
  · exact clip_write c.resources.out (fun _ hit => .inl hit) c.writeOut
  · simpa only [readWords,view_mem,restricted_read64] using c.one
  · rw [scope_view]
    have g := restricted_scope sc c.cpu.mem
    refine ⟨fun _ h => (protected_iff c.resources).mp (access_protected c.resources (g.read _ h)),
      fun _ h => (protected_iff c.resources).mp (access_protected c.resources (g.exec _ h)),?_⟩
    intro p h
    exact (g.write p h).elim (c.resources.out_inside p) (infinity_inside c.resources p)

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (callerScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (callerScope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  text : RAMWindow base (byteLength riscvSelectInstructions+2)
  data : ∀ p, (callerScope base c.cpu).protected p → RAMWindow p 1

def Execution {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : pointValue out.mem (layout c.cpu).out = (reference (firstPoint c.cpu) (secondPoint c.cpu)).1
  infinity : pointValue out.mem (layout c.cpu).work = (reference (firstPoint c.cpu) (secondPoint c.cpu)).2
  ret : out.pc = c.cpu.reg 1
  status : out.reg 10#5 = 0#64
  saved : ∀ r, protectedInt r → out.reg r = c.cpu.reg r
  frame : ∀ p, (callerScope base c.cpu).protected p → ¬(callerScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

/-- Sail execution in the full caller state and its exact serial frame. -/
private def Scheduled {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  Execution c env events out ∧
    (∀ e ∈ events, ∀ a ∈ e, CallAccess (accessScope base c.cpu) (memoryEvent a)) ∧
    ∃ serialOut, Path base c.cpu events serialOut ∧
      ∀ p, ¬(callerScope base c.cpu).exclusive p → serialOut.mem.cells p = c.cpu.mem.cells p

private theorem schedule {base : Addr} (c : Call base) (env : c.Environment)
    {out : CPU} {events : List (List Access)} (path : Path base (clipped c).cpu events out)
    (serial : SerialResult (clipped c).cpu out) :
    ∃ final, Scheduled c env events final ∧ Result c final ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (callerScope base c.cpu) (memoryEvent a) := by
  let sc := accessScope base c.cpu
  have seen : (clipped c).cpu = view sc c.cpu := rfl
  have exactAccess := path.borrowed_accesses (restricted_scope sc c.cpu.mem)
  have rights e (he : e ∈ events) a (ha : a ∈ e) := access_owned c.resources (exactAccess e he a ha)
  have held i hi := access_protected c.resources (code_held c i hi)
  obtain ⟨serialOut,full,endpoint,frame⟩ := restore_replay path c.cpu seen
  have within : ∀ e ∈ events, ∀ a ∈ e, a.Within (callerScope base c.cpu).protected := by
    intro e he a ha
    exact within_scope (rights e he a ha)
  obtain ⟨actual,walk,agreement⟩ :=
    full.scheduled env.schedule 0 (BorrowAgreement.refl _ _) within (fun i hi => held i (by omega))
  have scheduleCode : ScheduledCode env.schedule riscvSelectInstructions base c.cpu := by
    refine ⟨c.placement.image,⟨env.text,c.placement.exec,selector_sail.packed⟩,fun i hi => held i (by omega),?_⟩
    intro tick cpu ready
    have cells (i : Nat) (inside : i < byteLength riscvSelectInstructions+2) :=
      env.schedule.preserves tick cpu _ (held i inside)
    exact (canExec_cells_eq _ _ _ _ cells).symm.trans ready
  obtain ⟨machine,sail,viewState,system⟩ := walk.to_sail selector_sail scheduleCode env.data rights env.board env.initial
  have output := point_agrees _ _ _ c.resources.out
    (fun p hit => (agreement.memory p (.inr (.inl hit))).symm)
  have scratch := point_agrees _ _ _ (infinity_valid c.resources)
    (fun p hit => (agreement.memory p (.inr (.inr hit))).symm)
  have value := serial.value
  have infinity := serial.infinity
  rw [seen,endpoint] at value infinity
  simp only [firstPoint,secondPoint,layout_view,view_mem,readPoint_view,pointValue_view] at value infinity
  have ret := serial.ret
  have saved := serial.saved
  have status := serial.status
  rw [seen,endpoint] at ret saved
  rw [endpoint] at status
  have reg (r : Reg) : actual.reg r = serialOut.reg r := by simp only [CPU.reg,agreement.registers]
  exact ⟨actual,⟨⟨machine,sail,viewState,system⟩,exactAccess,serialOut,full,frame⟩,
    ⟨output.trans value,scratch.trans infinity,agreement.pc.symm.trans ret,(reg _).trans status,
      fun r hr => (reg r).trans (saved r hr),
      fun p granted outside => (agreement.memory p granted).symm.trans (frame p outside)⟩,rights⟩

private theorem scan_count (comparison : Bool) (s : CPU) (n : Nat) :
    (scanTrace comparison s n).length = n*(scanCode comparison).length := by
  induction n with
  | zero => simp [scanTrace]
  | succ n ih => simp only [scanTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private theorem fill_count (s : CPU) (n : Nat) : (fillTrace s n).length = n*fillCode.length := by
  induction n with
  | zero => simp [fillTrace]
  | succ n ih => simp only [fillTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private theorem loop_count (s : CPU) (n : Nat) : (loopTrace s n).length = n * iterationCode.length := by
  induction n with
  | zero => simp [loopTrace]
  | succ n ih => simp only [loopTrace, List.length_append, observations_length, aesOps,
      List.length_map, ih, Nat.succ_mul]

private def probeCount (p : Probe) := p.setup.length+6*(scanCode p.compare).length+p.finish.length

def stepBound :=
  selectorEntryCode.length + probeCount .sameS+probeCount .sameU+probeCount .secondZero+probeCount .firstZero+
  setupFill.length+6*fillCode.length+setupLoop.length+18 * iterationCode.length+selectorReturn.length

theorem trace_count (s : CPU) : (trace s).length = stepBound := by
  simp only [stepBound, trace, selectTrace, prepTrace, scanTraceAll, probeTrace, probeCount, List.length_append,
    observations_length, aesOps, List.length_map, scan_count, fill_count, loop_count]
  omega

private theorem paired {s t : CPU} (same : PublicFlow [0,1,2,10,11,12] s t) : trace s = trace t := by
  have stateA := selector_entry s
  have stateB := selector_entry t
  have later : PublicFlow selectorRegisters (selectorBody s) (selectorBody t) := by
    refine ⟨stateA.pc.trans ((congrArg (·+6#64) same.pc).trans stateB.pc.symm),?_⟩
    intro r present
    simp only [selectorRegisters,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (Crypto.RISCV64.reg_zero (selectorBody s)).trans (Crypto.RISCV64.reg_zero (selectorBody t)).symm
    · exact stateA.link.trans ((same.regs _ (by decide)).trans stateB.link.symm)
    · exact stateA.stack.trans ((same.regs _ (by decide)).trans stateB.stack.symm)
    · exact stateA.first.trans ((same.regs _ (by decide)).trans stateB.first.symm)
    · exact stateA.second.trans ((same.regs _ (by decide)).trans stateB.second.symm)
    · exact stateA.result.trans ((congrArg (·+576#64) (same.regs _ (by decide))).trans stateB.result.symm)
    · exact stateA.work.trans ((same.regs _ (by decide)).trans stateB.work.symm)
  have headerEvents : observations (aesOps selectorEntryCode) s = observations (aesOps selectorEntryCode) t := by
    change ([ [.fetch s.pc 2], [.fetch (s.pc+2#64) 4] ] : List (List Access)) =
      [ [.fetch t.pc 2], [.fetch (t.pc+2#64) 4] ]
    rw [same.pc]
  rw [trace,trace,headerEvents,selector_public later]

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun c => callerScope _ c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicFlow [0,1,2,10,11,12] a.cpu b.cpu

namespace bls_g1_add_select

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    have checked := serial (clipped c)
    obtain ⟨out,walk,result,rights⟩ := schedule c env checked.1 checked.2
    refine ⟨out,_,walk,(trace_count (clipped c).cpu).le,result,?_⟩
    intro e place a seen
    obtain ⟨access,mem,rfl⟩ := List.mem_map.mp seen
    exact rights e place access mem
  · intro base a b envA envB same _
    have sa := serial (clipped a)
    have sb := serial (clipped b)
    obtain ⟨outA,walkA,_,_⟩ := schedule a envA sa.1 sa.2
    obtain ⟨outB,walkB,_,_⟩ := schedule b envB sb.1 sb.2
    change PublicFlow [0,1,2,10,11,12] a.cpu b.cpu at same
    have sameClipped : PublicFlow [0,1,2,10,11,12] (clipped a).cpu (clipped b).cpu := ⟨same.pc,same.regs⟩
    rw [← paired sameClipped] at walkB
    exact ⟨outA,outB,trace (clipped a).cpu,_,⟨walkA,rfl⟩,⟨walkB,rfl⟩⟩

#print axioms equal

end bls_g1_add_select

end Crypto.BlsG1AddSelect.RISCV64
