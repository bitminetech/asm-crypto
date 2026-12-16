import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsG1Mul.ARMLocalSchedule
import Proofs.KzgFft.ARMPlatform

set_option maxRecDepth 23000
set_option maxHeartbeats 9000000

namespace Crypto.Kzg.Fft.ARM64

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

open Crypto.Kzg.BatchInverse (words residue words_same)

def scopeAt (base : Address) (s : State) (k : Nat) (inverse : Bool) : BorrowScope where
  shared p := (request s k inverse).shared p ∨ (⟨base,368⟩ : Region).Contains p ∨
    (⟨reversalBase base,104⟩ : Region).Contains p ∨
    (mulRegion ⟨s,k,inverse⟩).Contains p ∨ (addRegion ⟨s,k,inverse⟩).Contains p ∨
    (subRegion ⟨s,k,inverse⟩).Contains p ∨
    (strideRegion ⟨s,k,inverse⟩).Contains p ∨ (pool ⟨s,k,inverse⟩).Contains p
  exclusive p := (layoutAt s).area.Contains p ∨ (request s k inverse).state.Contains p

structure Call (base : Address) where
  cpu : State
  k : Nat
  inverse : Bool
  pc : cpu.pc = base
  disjoint : ∀ p, (scopeAt base cpu k inverse).exclusive p → ¬(scopeAt base cpu k inverse).shared p
  invocation : Admission ⟨restrictedCPU (scopeAt base cpu k inverse) cpu,k,inverse⟩

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := restrictedCPU (scopeAt base c.cpu c.k c.inverse) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu c.k c.inverse) (fun _ => True)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = 0#64
  output : words (request c.cpu c.k c.inverse).state out.mem 0 (request c.cpu c.k c.inverse).n = (request c.cpu c.k c.inverse).answer c.cpu.mem
  frame : ∀ p, (scopeAt base c.cpu c.k c.inverse).protected p → ¬(layoutAt c.cpu).area.Contains p →
    ¬(request c.cpu c.k c.inverse).state.Contains p → out.mem.cells p = c.cpu.mem.cells p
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

private theorem request_eq {base : Address} (c : Call base) :
    request c.localCPU c.k c.inverse = request c.cpu c.k c.inverse := by
  simp only [request,Call.localCPU,restrictedCPU,view_reg]

private theorem inputs_eq {base : Address} (c : Call base) (r : Request) :
    r.answer c.localCPU.mem = r.answer c.cpu.mem := by
  suffices h : ∀ a i n, words a c.localCPU.mem i n = words a c.cpu.mem i n by
    simp only [Request.answer,h]
  intro a i n
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih]
    simp only [residue, readLimbs, Call.localCPU, restrictedCPU, view_mem, restricted_read64]

private theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {u : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.localCPU events u) (r : Result ⟨c.localCPU,c.k,c.inverse⟩ u) (plat : BlsG1Compress.ARM64.Platform c.localCPU u) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ ScheduledResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu c.k c.inverse) (observedAccessEvent e) := by
  have grants := path.borrowed_accesses (view_scoped (scopeAt base c.cpu c.k c.inverse) c.cpu.mem)
  obtain ⟨full, fullPath, localOut, outside⟩ := restore_linked_path path c.cpu rfl
  obtain ⟨out, scheduled, cpu, mem⟩ := scheduled_owned fullPath grants env 0 c.cpu rfl (fun _ _ => rfl)
  rw [localOut] at plat
  have platform := platform_of_view (scopeAt base c.cpu c.k c.inverse) plat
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
  · have v : (request c.localCPU c.k c.inverse).Valid := c.invocation.ready.layout.valid
    rw [request_eq] at v
    have original := r.output
    change words (request c.localCPU c.k c.inverse).state (restrictedCPU (scopeAt base c.cpu c.k c.inverse) full).mem 0 (request c.localCPU c.k c.inverse).n =
      (request c.localCPU c.k c.inverse).answer c.localCPU.mem at original
    rw [request_eq,inputs_eq] at original
    refine Eq.trans (words_same v.state 0 _ (by simp [Request.state]) ?_) original
    intro j _ hj p hit
    have h : (scopeAt base c.cpu c.k c.inverse).exclusive p := .inr (v.dataSlot (by simpa using hj) p hit)
    exact (mem p (.inr h)).symm.trans (view_owned_cells _ full p h).symm
  · intro p held offStack offOutput
    exact (mem p held).symm.trans (outside p (fun h => h.elim offStack offOutput))

def SameCaller {base : Address} (a b : Call base) :=
  Public ⟨a.cpu,a.k,a.inverse⟩ ⟨b.cpu,b.k,b.inverse⟩ ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private theorem paired_local {base : Address} (a b : Call base) (same : SameCaller a b) :
    ∃ u v e, LinkedExecution (imageAt base) a.localCPU e u ∧
      LinkedExecution (imageAt base) b.localCPU e v ∧ e.length ≤ instructionBound a.k ∧
      Result ⟨a.localCPU,a.k,a.inverse⟩ u ∧ Result ⟨b.localCPU,b.k,b.inverse⟩ v := by
  have pub : Public ⟨a.localCPU,a.k,a.inverse⟩ ⟨b.localCPU,b.k,b.inverse⟩ :=
    ⟨same.1.base,same.1.stack,(request_eq a).trans (same.1.req.trans (request_eq b).symm)⟩
  obtain ⟨u,v,e,x,y,n,f,g⟩ := local_pair pub a.invocation b.invocation same.2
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
      events.length ≤ instructionBound a.k ∧ ScheduledResult a u ∧ ScheduledResult b v := by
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
  scope := fun {base} c => scopeAt base c.cpu c.k c.inverse
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := ScheduledResult
  stepBound := fun c => instructionBound c.k
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SameCaller a b

namespace kzg_fft

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_,_,events,one,_,bound,result,_⟩ :=
      paired_local c c ⟨⟨rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨out,run,result,grants⟩ := realize c env one result (path_platform one)
    exact ⟨out, events, run, bound, result,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ grants e hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, runA, runB, _, _, _⟩ :=
      scheduled_pair a b envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_fft
end Crypto.Kzg.Fft.ARM64
