import Proofs.KzgProofImpl.Original
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsG1Mul.ARMLocalSchedule
import Proofs.KzgProofImpl.ARMPlatform
import Proofs.KzgProofImpl.ARMLocal

set_option maxRecDepth 23000
set_option maxHeartbeats 480000

namespace Crypto.Kzg.ProofImpl.ARM64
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


open EthLib.Cryptography.Kzg (TrustedSetup)

def scopeAt (s : State) (rom : Address → Prop) : BorrowScope where
  shared p := (request s).shared p ∨ rom p
  exclusive p := (layoutAt s).area.Contains p ∨ (request s).writable p

structure Call (base : Address) where
  cpu : State
  pc : cpu.pc = base
  rom : Address → Prop
  linearROM : Region → Prop
  setup : TrustedSetup
  disjoint : ∀ p, (scopeAt cpu rom).exclusive p → ¬(scopeAt cpu rom).shared p
  invocation : Invocation linearROM ⟨restrictedCPU (scopeAt cpu rom) cpu⟩ setup

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := restrictedCPU (scopeAt c.cpu c.rom) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt c.cpu c.rom) (fun _ => True)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  output : (request c.cpu).Result c.setup c.cpu.mem out.mem
  frame : ∀ p, (scopeAt c.cpu c.rom).protected p → ¬(layoutAt c.cpu).area.Contains p →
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

private theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {u : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.localCPU events u) (r : Result ⟨c.localCPU⟩ c.setup u) (plat : BlsG1Compress.ARM64.Platform c.localCPU u) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ ScheduledResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt c.cpu c.rom) (observedAccessEvent e) := by
  have grants := path.borrowed_accesses (view_scoped (scopeAt c.cpu c.rom) c.cpu.mem)
  obtain ⟨full, fullPath, localOut, outside⟩ := restore_linked_path path c.cpu rfl
  obtain ⟨out, scheduled, cpu, mem⟩ := scheduled_owned fullPath grants env 0 c.cpu rfl (fun _ _ => rfl)
  rw [localOut] at plat
  have platform := platform_of_view (scopeAt c.cpu c.rom) plat
  have reg (x : Arm64.Reg) : out.readReg64 x = full.readReg64 x := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 x) cpu).symm
  rw [localOut] at r

  refine ⟨out,scheduled,⟨?_,?_,
    (congrArg State.pc cpu).symm.trans r.pc, (congrArg State.sp cpu).symm.trans r.stack,
    (congrArg State.status cpu).symm.trans r.live, fun i => (reg _).trans (r.saved i),
    ⟨(reg .x18).trans (platform.regs 18#5 (by decide)),
      (congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩⟩, grants⟩

  · have original : (request c.localCPU).Result c.setup c.localCPU.mem (restrictedCPU (scopeAt c.cpu c.rom) full).mem := r.output
    have valid : (request c.localCPU).Valid := c.invocation.initial.ready.layout.valid
    rw [request_eq] at original valid
    have result := Request.Result.original (m := c.cpu.mem) (scopeAt c.cpu c.rom) original
    exact result.keep valid (fun p hp => (mem p (.inr (.inr hp))).symm.trans
      (view_owned_cells (scopeAt c.cpu c.rom) full p (.inr hp)).symm)
  · intro p held offStack offOutput
    exact (mem p held).symm.trans (outside p (fun h => h.elim offStack offOutput))

def SameCaller {base : Address} (a b : Call base) :=
  Public ⟨a.localCPU⟩ ⟨b.localCPU⟩ ∧ a.linearROM = b.linearROM ∧
    point ⟨a.localCPU⟩ = point ⟨b.localCPU⟩ ∧
    (request a.localCPU).eval.polynomial a.localCPU.mem = (request b.localCPU).eval.polynomial b.localCPU.mem ∧
    a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

private theorem paired_local {base : Address} (a b : Call base) (same : SameCaller a b) :
    ∃ u v e, LinkedExecution (imageAt base) a.localCPU e u ∧
      LinkedExecution (imageAt base) b.localCPU e v ∧ e.length ≤ instructionBound ⟨a.localCPU⟩ ∧
      Result ⟨a.localCPU⟩ a.setup u ∧ Result ⟨b.localCPU⟩ b.setup v := by
  have other := b.invocation
  rw [← same.2.1] at other
  obtain ⟨u,v,e,x,y,n,f,g⟩ := local_pair same.1 a.invocation other same.2.2.1 same.2.2.2.1 same.2.2.2.2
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
  scope := fun {base} c => scopeAt c.cpu c.rom
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := ScheduledResult
  stepBound := fun c => instructionBound ⟨c.localCPU⟩
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SameCaller a b

namespace kzg_proof_impl

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_,_,events,one,_,bound,result,_⟩ :=
      paired_local c c ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    obtain ⟨out,run,result,grants⟩ := realize c env one result (path_platform one)
    exact ⟨out, events, run, bound, result,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ grants e hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, runA, runB, _, _, _⟩ :=
      scheduled_pair a b envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_proof_impl

end Crypto.Kzg.ProofImpl.ARM64
