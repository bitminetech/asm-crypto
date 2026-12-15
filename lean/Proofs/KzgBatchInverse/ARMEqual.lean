import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsG1Mul.ARMLocalSchedule
import Proofs.KzgBatchInverse.ARMPlatform

set_option maxRecDepth 23000
set_option maxHeartbeats 9000000

namespace Crypto.Kzg.BatchInverse.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12Mul.ARM64 (view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.BlsG1Compress.ARM64 (platform_of_view)

open Crypto.P256.ModAdd.ARM64 (readLimbs)
noncomputable abbrev restrictedCPU := Crypto.BlsFp12Mul.ARM64.view
open Crypto.BlsFp12Mul.ARM64 (view_mem view_reg)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

def scopeAt (base : Address) (s : State) : BorrowScope where
  shared p := (request s).shared p ∨ (⟨base,376⟩ : Region).Contains p ∨
    (Crypto.Kzg.FrInverse.Qualified.ARM64.codeRegion (inverseBase base)).Contains p ∨
    (Inversion.exponent (inverseBase base)).Contains p ∨
    (Crypto.Kzg.FrPow.ARM64.codeRegion (Inversion.powerAt (inverseBase base))).Contains p ∨
    (Crypto.Kzg.FrPow.ARM64.multiplyRegion (Inversion.powerAt (inverseBase base))).Contains p ∨
    (Crypto.Kzg.FrPow.ARM64.oneRegion (Inversion.powerAt (inverseBase base))).Contains p ∨
    (Crypto.Kzg.FrPow.ARM64.constantsRegion (Inversion.powerAt (inverseBase base))).Contains p
  exclusive p := (layoutAt s).area.Contains p ∨ (request s).dest.Contains p

structure Call (base : Address) where
  cpu : State
  pc : cpu.pc = base
  disjoint : ∀ p, (scopeAt base cpu).exclusive p → ¬(scopeAt base cpu).shared p
  invocation : Resources ⟨restrictedCPU (scopeAt base cpu) cpu⟩

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := restrictedCPU (scopeAt base c.cpu) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = 0#64
  output : (request c.cpu).outputs out.mem = reference ((request c.cpu).inputs c.cpu.mem)
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(layoutAt c.cpu).area.Contains p →
    ¬(request c.cpu).dest.Contains p → out.mem.cells p = c.cpu.mem.cells p
  pc : out.pc = c.cpu.readReg64 .lr
  stackRestored : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0

private theorem view_owned_cells (scope : BorrowScope) (s : State) (p : Address)
    (owned : scope.exclusive p) : (restrictedCPU scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    show scope.protected p from .inr owned, owned]

private theorem request_eq {base : Address} (c : Call base) : request c.localCPU = request c.cpu := by
  simp only [request,Request.read,args,Call.localCPU,restrictedCPU,view_mem,view_reg,restricted_read64]

private theorem inputs_eq {base : Address} (c : Call base) (r : Request) :
    r.inputs c.localCPU.mem = r.inputs c.cpu.mem := by
  suffices ∀ i n, words r.source c.localCPU.mem i n = words r.source c.cpu.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue, readLimbs, Call.localCPU, restrictedCPU, view_mem, restricted_read64]

private theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {u : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.localCPU events u) (r : Result c.localCPU u) (plat : BlsG1Compress.ARM64.Platform c.localCPU u) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ ScheduledResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  have grants := path.borrowed_accesses (view_scoped (scopeAt base c.cpu) c.cpu.mem)
  obtain ⟨full, fullPath, localOut, outside⟩ := restore_linked_path path c.cpu rfl
  obtain ⟨out, scheduled, cpu, mem⟩ := scheduled_owned fullPath grants env 0 c.cpu rfl (fun _ _ => rfl)
  rw [localOut] at plat
  have platform := platform_of_view (scopeAt base c.cpu) plat
  have reg (x : Arm64.Reg) : out.readReg64 x = full.readReg64 x := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 x) cpu).symm
  rw [localOut] at r
  refine ⟨out, scheduled, ⟨(reg .x0).trans r.status, ?_, ?_,
    (congrArg State.pc cpu).symm.trans r.pc, (congrArg State.sp cpu).symm.trans r.stack,
    (congrArg State.status cpu).symm.trans r.live, fun i => (reg _).trans (r.saved i),
    ⟨(reg .x18).trans (platform.regs 18#5 (by decide)),
      (congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩⟩, grants⟩
  · have v : (request c.localCPU).Valid := c.invocation.ready.layout.valid
    rw [request_eq] at v
    have original := r.output
    change (request c.localCPU).outputs (restrictedCPU (scopeAt base c.cpu) full).mem =
      reference ((request c.localCPU).inputs c.localCPU.mem) at original
    rw [request_eq,inputs_eq] at original
    refine Eq.trans (words_same v.output 0 _ (by simp [Request.dest]) ?_) original
    intro j _ hj p hit
    have h : (scopeAt base c.cpu).exclusive p := .inr (v.writes (by simpa using hj) p hit)
    exact (mem p (.inr h)).symm.trans (view_owned_cells _ full p h).symm
  · intro p held offStack offOutput
    exact (mem p held).symm.trans (outside p (fun h => h.elim offStack offOutput))

def SameCaller {base : Address} (a b : Call base) :=
  Public ⟨a.cpu⟩ ⟨b.cpu⟩ ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr ∧
    (request a.cpu).inputs a.cpu.mem = (request b.cpu).inputs b.cpu.mem

private theorem paired_local {base : Address} (a b : Call base) (same : SameCaller a b) :
    ∃ u v e, LinkedExecution (imageAt base) a.localCPU e u ∧
      LinkedExecution (imageAt base) b.localCPU e v ∧ e.length ≤ instructionBound (request a.cpu) ∧
      Result a.localCPU u ∧ Result b.localCPU v := by
  have pub : Public ⟨a.localCPU⟩ ⟨b.localCPU⟩ :=
    ⟨same.1.base,same.1.stack,(request_eq a).trans (same.1.req.trans (request_eq b).symm)⟩
  have inputs : (request a.localCPU).inputs a.localCPU.mem = (request b.localCPU).inputs b.localCPU.mem := by
    rw [request_eq,request_eq,inputs_eq,inputs_eq]
    exact same.2.2
  obtain ⟨u,v,e,x,y,n,f,g⟩ := local_pair pub a.invocation b.invocation same.2.1 inputs
  have pa : a.localCPU.pc = base := a.pc
  have pb : b.localCPU.pc = base := b.pc
  change LinkedExecution (imageAt a.localCPU.pc) a.localCPU e u at x
  change LinkedExecution (imageAt b.localCPU.pc) b.localCPU e v at y
  change e.length ≤ instructionBound (request a.localCPU) at n
  rw [pa] at x
  rw [pb] at y
  rw [request_eq] at n
  exact ⟨u,v,e,x,y,n,f,g⟩

theorem scheduled_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : SameCaller a b) :
    ∃ u v events, LinkedSchedule (imageAt base) left 0 a.cpu events u ∧
      LinkedSchedule (imageAt base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound (request a.cpu) ∧ ScheduledResult a u ∧ ScheduledResult b v := by
  obtain ⟨_,_,events,one,two,bound,ra,rb⟩ := paired_local a b same
  obtain ⟨outA,runA,valueA,_⟩ := realize a left one ra (path_platform one)
  obtain ⟨outB,runB,valueB,_⟩ := realize b right two rb (path_platform two)
  exact ⟨outA, outB, events, runA, runB, bound, valueA, valueB⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := ScheduledResult
  stepBound := fun c => instructionBound (request c.cpu)
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SameCaller a b

namespace kzg_batch_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_,_,events,one,_,bound,result,_⟩ :=
      paired_local c c ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩
    obtain ⟨out,run,result,grants⟩ := realize c env one result (path_platform one)
    exact ⟨out, events, run, bound, result,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ grants e hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, runA, runB, _, _, _⟩ :=
      scheduled_pair a b envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_batch_inverse
end Crypto.Kzg.BatchInverse.ARM64
