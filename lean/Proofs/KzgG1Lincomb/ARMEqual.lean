import Proofs.KzgG1Lincomb.Transport
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsG1Mul.ARMLocalSchedule
import Proofs.KzgG1Lincomb.ARMLocal

set_option maxRecDepth 23000
set_option maxHeartbeats 9000000

namespace Crypto.Kzg.G1Lincomb.ARM64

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

def scopeAt (base : Address) (s : State) (n size : Nat) (rom : Rom) : BorrowScope where
  shared p := (request s n size).shared p ∨ (⟨base,564⟩ : Region).Contains p ∨
    (∃ a, rom a ∧ a.Contains p)
  exclusive p := (layoutAt s).area.Contains p ∨ (request s n size).writable p

structure Call (base : Address) where
  cpu : State
  n : Nat
  size : Nat
  rom : Rom
  pc : cpu.pc = base
  disjoint : ∀ p, (scopeAt base cpu n size rom).exclusive p → ¬(scopeAt base cpu n size rom).shared p
  invocation : Admission rom ⟨restrictedCPU (scopeAt base cpu n size rom) cpu,n,size⟩

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := restrictedCPU (scopeAt base c.cpu c.n c.size c.rom) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu c.n c.size c.rom) (fun _ => True)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  output : (request c.cpu c.n c.size).Result c.cpu.mem out.mem (out.readReg64 .x0)
  rollback : out.readReg64 .x0 ≠ 0 → ∀ p, (request c.cpu c.n c.size).writable p →
    out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scopeAt base c.cpu c.n c.size c.rom).protected p → ¬(layoutAt c.cpu).area.Contains p →
    ¬(request c.cpu c.n c.size).writable p → out.mem.cells p = c.cpu.mem.cells p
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
    request c.localCPU c.n c.size = request c.cpu c.n c.size := by
  simp only [request,Call.localCPU,restrictedCPU,view_reg]

private theorem scalar_view {base : Address} (c : Call base) (r : Request) :
    r.xs c.localCPU.mem = r.xs c.cpu.mem := by
  unfold Request.xs Crypto.Kzg.Fft.values
  simp only [Crypto.Kzg.Fft.cells,residue,readLimbs,Call.localCPU,restrictedCPU,view_mem,restricted_read64]

private theorem transfer_inputs {base : Address} (c : Call base) (r : Request) (m : Arm64.Memory)
    {code : BitVec 64} (original : r.Result c.localCPU.mem m code) : r.Result c.cpu.mem m code := by
  have pts : r.src c.localCPU.mem = r.src c.cpu.mem := by
    unfold Request.src
    simp only [Crypto.Kzg.G1Fft.cells,Call.localCPU,restrictedCPU,view_mem,Crypto.BlsG1Double.readPoint,
      Crypto.BlsFpNeg.ARM64.readWords,restricted_read64]
  unfold Request.Result at original
  rw [pts,scalar_view] at original
  exact original

private theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {u : State} {events : List InstructionObservation}
    (path : LinkedExecution (programs base) c.localCPU events u) (r : Result ⟨c.localCPU,c.n,c.size⟩ u) (plat : BlsG1Compress.ARM64.Platform c.localCPU u) :
    ∃ out, LinkedSchedule (programs base) env 0 c.cpu events out ∧ ScheduledResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu c.n c.size c.rom) (observedAccessEvent e) := by
  have grants := path.borrowed_accesses (view_scoped (scopeAt base c.cpu c.n c.size c.rom) c.cpu.mem)
  obtain ⟨full, fullPath, localOut, outside⟩ := restore_linked_path path c.cpu rfl
  obtain ⟨out, scheduled, cpu, mem⟩ := scheduled_owned fullPath grants env 0 c.cpu rfl (fun _ _ => rfl)
  rw [localOut] at plat
  have platform := platform_of_view (scopeAt base c.cpu c.n c.size c.rom) plat
  have reg (x : Arm64.Reg) : out.readReg64 x = full.readReg64 x := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 x) cpu).symm
  rw [localOut] at r
  refine ⟨out, scheduled, ⟨?_, ?_, ?_,
    (congrArg State.pc cpu).symm.trans r.pc, (congrArg State.sp cpu).symm.trans r.stack,
    (congrArg State.status cpu).symm.trans r.live, fun i => (reg _).trans (r.saved i),
    ⟨(reg .x18).trans (platform.regs 18#5 (by decide)),
      (congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩⟩, grants⟩
  · have v : (request c.localCPU c.n c.size).Valid := c.invocation.ready.layout.valid
    rw [request_eq] at v
    have original := r.output
    change (request c.localCPU c.n c.size).Result c.localCPU.mem (restrictedCPU (scopeAt base c.cpu c.n c.size c.rom) full).mem (full.readReg64 .x0) at original
    rw [request_eq] at original
    rw [reg .x0]
    apply Request.Result.transport v (transfer_inputs c _ _ original)
    intro p hit
    have h : (scopeAt base c.cpu c.n c.size c.rom).exclusive p := .inr (.inr hit)
    exact (mem p (.inr h)).symm.trans (view_owned_cells _ full p h).symm
  · intro ne p hit
    have owned : (scopeAt base c.cpu c.n c.size c.rom).exclusive p := .inr hit
    have layout := c.invocation.ready.layout
    have off : ¬(layoutAt c.localCPU).area.Contains p := by
      apply layout.apart p
      apply Or.inr
      change (request c.localCPU c.n c.size).writable p
      rw [request_eq];exact hit
    rw [reg .x0] at ne
    have keep := r.rollback ne p off
    exact (mem p (.inr owned)).symm.trans ((view_owned_cells _ full p owned).symm.trans
      (keep.trans (view_owned_cells _ c.cpu p owned)))
  · intro p held offStack offOutput
    exact (mem p held).symm.trans (outside p (fun h => h.elim offStack offOutput))

def SameCaller {base : Address} (a b : Call base) :=
  Public ⟨a.cpu,a.n,a.size⟩ ⟨b.cpu,b.n,b.size⟩ ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr ∧ a.rom = b.rom

private theorem paired_local {base : Address} (a b : Call base) (same : SameCaller a b) :
    ∃ u v e, Walk base a.localCPU e u ∧
      Walk base b.localCPU e v ∧ e.length ≤ instructionBound a.n ∧
      Result ⟨a.localCPU,a.n,a.size⟩ u ∧ Result ⟨b.localCPU,b.n,b.size⟩ v := by
  have pub : Public ⟨a.localCPU,a.n,a.size⟩ ⟨b.localCPU,b.n,b.size⟩ :=
    ⟨(request_eq a).trans (same.1.req.trans (request_eq b).symm),same.1.stack,same.1.base,by
      change (request a.localCPU a.n a.size).xs a.localCPU.mem =
        (request a.localCPU a.n a.size).xs b.localCPU.mem
      rw [request_eq,scalar_view,scalar_view]
      exact same.1.scalars⟩
  obtain ⟨u,v,e,x,y,n,f,g⟩ := local_pair pub a.invocation (same.2.2.symm ▸ b.invocation) same.2.1
  have pa : a.localCPU.pc = base := a.pc
  have pb : b.localCPU.pc = base := b.pc
  change Walk a.localCPU.pc a.localCPU e u at x
  change Walk b.localCPU.pc b.localCPU e v at y
  rw [pa] at x
  rw [pb] at y
  exact ⟨u,v,e,x,y,n,f,g⟩

theorem scheduled_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : SameCaller a b) :
    ∃ u v events, LinkedSchedule (programs base) left 0 a.cpu events u ∧
      LinkedSchedule (programs base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound a.n ∧ ScheduledResult a u ∧ ScheduledResult b v := by
  obtain ⟨_,_,events,one,two,bound,ra,rb⟩ := paired_local a b same
  obtain ⟨outA,runA,valueA,_⟩ := realize a left one.1 ra one.2
  obtain ⟨outB,runB,valueB,_⟩ := realize b right two.1 rb two.2
  exact ⟨outA, outB, events, runA, runB, bound, valueA, valueB⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu c.n c.size c.rom
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := ScheduledResult
  stepBound := fun c => instructionBound c.n
  scheduled := fun {base} c env events out => LinkedSchedule (programs base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (programs base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SameCaller a b

namespace kzg_g1_lincomb

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_,_,events,one,_,bound,result,_⟩ :=
      paired_local c c ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
    obtain ⟨out,run,result,grants⟩ := realize c env one.1 result one.2
    exact ⟨out, events, run, bound, result,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ grants e hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, runA, runB, _, _, _⟩ :=
      scheduled_pair a b envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_g1_lincomb
end Crypto.Kzg.G1Lincomb.ARM64
