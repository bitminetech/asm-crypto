import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsG1Mul.ARMLocalSchedule
import Proofs.KzgEvaluate.ARMPlatform
import Proofs.KzgEvaluate.ARMLocal

set_option maxRecDepth 23000
set_option maxHeartbeats 480000

namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Kzg.BatchInverse (words residue)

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
  shared p := (request s).shared p ∨ (⟨base,288⟩ : Region).Contains p ∨
    (⟨batchBase base,376⟩ : Region).Contains p ∨ (⟨addBase base,96⟩ : Region).Contains p ∨
    (⟨subBase base,96⟩ : Region).Contains p ∨ (⟨(Context.mk s).count,8⟩ : Region).Contains p ∨
    (Context.mk s).imageCell p ∨
    (Crypto.Kzg.FrInverse.Qualified.ARM64.codeRegion (BatchInverse.ARM64.inverseBase (batchBase base))).Contains p ∨
    (BatchInverse.ARM64.Inversion.exponent (BatchInverse.ARM64.inverseBase (batchBase base))).Contains p ∨
    (Crypto.Kzg.FrPow.ARM64.codeRegion (BatchInverse.ARM64.Inversion.powerAt (BatchInverse.ARM64.inverseBase (batchBase base)))).Contains p ∨
    (Crypto.Kzg.FrPow.ARM64.multiplyRegion (BatchInverse.ARM64.Inversion.powerAt (BatchInverse.ARM64.inverseBase (batchBase base)))).Contains p ∨
    (Crypto.Kzg.FrPow.ARM64.oneRegion (BatchInverse.ARM64.Inversion.powerAt (BatchInverse.ARM64.inverseBase (batchBase base)))).Contains p ∨
    (Crypto.Kzg.FrPow.ARM64.constantsRegion (BatchInverse.ARM64.Inversion.powerAt (BatchInverse.ARM64.inverseBase (batchBase base)))).Contains p
  exclusive p := (layoutAt s).area.Contains p ∨ (request s).writable p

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
  output : residue out.mem (request c.cpu).result = FrInverse.encodeValue ((request c.cpu).answer c.cpu.mem)
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(layoutAt c.cpu).area.Contains p →
    ¬(request c.cpu).writable p → out.mem.cells p = c.cpu.mem.cells p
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
  simp only [request,Call.localCPU,restrictedCPU,view_mem,view_reg,restricted_read64]

private theorem inputs_eq {base : Address} (c : Call base) (r : Request) :
    r.inputs c.localCPU.mem = r.inputs c.cpu.mem := by
  suffices ∀ i n, words r.input c.localCPU.mem i n = words r.input c.cpu.mem i n from this 0 _
  intro i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue, readLimbs, Call.localCPU, restrictedCPU, view_mem, restricted_read64]

private theorem output_same {r : Request} (v : r.Valid) (m n : Arm64.Memory)
    (eq : ∀ p, r.dest.Contains p → m.cells p = n.cells p) : residue m r.result = residue n r.result :=
  by
    have z : r.result = r.dest.base := rfl
    rw [z]
    exact BatchInverse.scalar_same (a := r.dest) (m := m) (n := n) v.result rfl eq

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
    change residue (restrictedCPU (scopeAt base c.cpu) full).mem (request c.localCPU).result =
      FrInverse.encodeValue ((request c.localCPU).answer c.localCPU.mem) at original
    rw [request_eq,Request.answer,Request.polynomial,inputs_eq] at original
    have answer : residue (restrictedCPU (scopeAt base c.cpu) full).mem (request c.cpu).result =
      FrInverse.encodeValue ((request c.cpu).answer c.cpu.mem) := by
      simpa only [Request.answer,Request.polynomial,Request.atZ,residue,readLimbs,Call.localCPU,restrictedCPU,view_mem,restricted_read64] using original
    have eq : ∀ p, (request c.cpu).dest.Contains p → out.mem.cells p = (restrictedCPU (scopeAt base c.cpu) full).mem.cells p := by
      intro p hit
      have h : (scopeAt base c.cpu).exclusive p := .inr (.inr hit)
      exact (mem p (.inr h)).symm.trans (view_owned_cells _ full p h).symm
    exact (output_same v out.mem (restrictedCPU (scopeAt base c.cpu) full).mem eq).trans answer
  · intro p held offStack offOutput
    exact (mem p held).symm.trans (outside p (fun h => h.elim offStack offOutput))

def SameCaller {base : Address} (a b : Call base) :=
  Public ⟨a.cpu⟩ ⟨b.cpu⟩ ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr ∧
    (request a.cpu).atZ a.cpu.mem = (request b.cpu).atZ b.cpu.mem

private theorem paired_local {base : Address} (a b : Call base) (same : SameCaller a b) :
    ∃ u v e, LinkedExecution (imageAt base) a.localCPU e u ∧
      LinkedExecution (imageAt base) b.localCPU e v ∧ e.length ≤ instructionBound ⟨a.localCPU⟩ ∧
      Result a.localCPU u ∧ Result b.localCPU v := by
  have pub : Public ⟨a.localCPU⟩ ⟨b.localCPU⟩ :=
    ⟨same.1.base,same.1.stack,(request_eq a).trans (same.1.req.trans (request_eq b).symm)⟩
  have inputs : (Context.mk a.localCPU).point = (Context.mk b.localCPU).point := by
    change (request a.localCPU).atZ a.localCPU.mem = (request b.localCPU).atZ b.localCPU.mem
    rw [request_eq,request_eq]
    simpa only [Request.atZ,residue,readLimbs,Call.localCPU,restrictedCPU,view_mem,restricted_read64] using same.2.2
  obtain ⟨u,v,e,x,y,n,f,g⟩ := local_pair pub a.invocation b.invocation same.2.1 inputs
  have pa : a.localCPU.pc = base := a.pc
  have pb : b.localCPU.pc = base := b.pc
  change LinkedExecution (imageAt a.localCPU.pc) a.localCPU e u at x
  change LinkedExecution (imageAt b.localCPU.pc) b.localCPU e v at y
  rw [pa] at x
  rw [pb] at y
  exact ⟨u,v,e,x,y,n,f,g⟩

theorem scheduled_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : SameCaller a b) :
    ∃ u v events, LinkedSchedule (imageAt base) left 0 a.cpu events u ∧
      LinkedSchedule (imageAt base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound ⟨a.localCPU⟩ ∧ ScheduledResult a u ∧ ScheduledResult b v := by
  obtain ⟨_,_,events,one,two,bound,ra,rb⟩ := paired_local a b same
  obtain ⟨outA,runA,valueA,_⟩ := realize a left one ra (path_platform one)
  obtain ⟨outB,runB,valueB,_⟩ := realize b right two rb (path_platform two)
  exact ⟨outA, outB, events, runA, runB, bound, valueA, valueB⟩

noncomputable def specification : BorrowedNative where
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
  stepBound := fun c => instructionBound ⟨c.localCPU⟩
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SameCaller a b

namespace kzg_evaluate

noncomputable def requirements : Stateless.Requirements := specification.requirements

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

end kzg_evaluate

open Crypto.Kzg.BatchInverse (residue)

theorem reference_output {base} (c : Call base) {out} (h : ScheduledResult c out) :
    reference (residue c.cpu.mem (request c.cpu).z) ((request c.cpu).inputs c.cpu.mem) =
      .ok (residue out.mem (request c.cpu).result) := by
  have valid : (request c.localCPU).Canonical c.localCPU.mem := c.invocation.inputs.valid
  rw [request_eq] at valid
  have eq := valid.answer_eq
  rw [Request.answer,Request.polynomial,inputs_eq] at eq
  rw [h.output]
  simpa only [Request.answer,Request.polynomial,Request.atZ,residue,readLimbs,Call.localCPU,restrictedCPU,
    view_mem,restricted_read64] using eq

#print axioms reference_output
end Crypto.Kzg.Evaluate.ARM64
