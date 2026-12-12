import Proofs.BlsKeyValidate.ARMSerial
import Proofs.BlsKeyValidate.ARMPlatform

set_option maxRecDepth 23000
set_option maxHeartbeats 9000000

namespace Crypto.BlsKeyValidate.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes inputBytes_view word_of_same_cells)
open Crypto.BlsKeyValidatePoint.ARM64 (SamePublic)

structure Call (base : Address) where
  cpu : State
  invocation : Resources base (view (scopeAt base cpu) cpu)

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := view (scopeAt base c.cpu) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = 0
  value : out.mem.read64 (output c.cpu).base = reference (inputBytes c.cpu)
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(stack c.cpu).Contains p →
    ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  pc : out.pc = c.cpu.readReg64 .lr
  stackRestored : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0

private theorem view_owned_cells (scope : BorrowScope) (s : State) (p : Address)
    (owned : scope.exclusive p) : (view scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    show scope.protected p from .inr owned, owned]

private theorem output_cells {base : Address} (c : Call base) {m n : Arm64.Memory}
    (same : ∀ p, (output c.cpu).Contains p → m.cells p = n.cells p) :
    m.read64 (output c.cpu).base = n.read64 (output c.cpu).base := by
  have agree := word_of_same_cells (output c.cpu) c.invocation.outputValid 0
    (by decide : 0 + 8 ≤ 8) same
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using agree

private theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {u : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.localCPU events u) (r : Result c.localCPU u) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ ScheduledResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  have grants := path.borrowed_accesses (view_scoped (scopeAt base c.cpu) c.cpu.mem)
  obtain ⟨full, fullPath, localOut, outside⟩ := restore_linked_path path c.cpu rfl
  obtain ⟨out, scheduled, cpu, mem⟩ := scheduled_owned fullPath grants env 0 c.cpu rfl (fun _ _ => rfl)
  have platform := path_platform fullPath
  have reg (x : Arm64.Reg) : out.readReg64 x = full.readReg64 x := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 x) cpu).symm
  rw [localOut] at r
  have input : inputBytes c.localCPU = inputBytes c.cpu := inputBytes_view _ _
  refine ⟨out, scheduled, ⟨(reg .x0).trans r.status, ?_, ?_,
    (congrArg State.pc cpu).symm.trans r.pc, (congrArg State.sp cpu).symm.trans r.stackRestored,
    (congrArg State.status cpu).symm.trans r.live, fun i => (reg _).trans (r.saved i),
    ⟨(reg .x18).trans (platform.regs 18#5 (by decide)),
      (congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩⟩, grants⟩
  · refine (output_cells c (fun p hit => (mem p (.inr (.inr hit))).symm)).trans ?_
    have kept := output_cells c (fun p hit => view_owned_cells (scopeAt base c.cpu) full p (.inr hit))
    exact kept.symm.trans (r.value.trans (congrArg reference input))
  · intro p held offStack offOutput
    exact (mem p held).symm.trans (outside p (fun h => h.elim offStack offOutput))

private theorem same_local {base : Address} {a b : Call base} (same : SamePublic a.cpu b.cpu) :
    SamePublic a.localCPU b.localCPU :=
  ⟨same.stack, same.input, same.output, same.link,
    (inputBytes_view _ _).trans (same.bytes.trans (inputBytes_view _ _).symm)⟩

theorem scheduled_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : SamePublic a.cpu b.cpu) :
    ∃ u v events, LinkedSchedule (imageAt base) left 0 a.cpu events u ∧
      LinkedSchedule (imageAt base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound ∧ ScheduledResult a u ∧ ScheduledResult b v := by
  obtain ⟨_, _, events, pathA, pathB, bound, resultA, resultB⟩ :=
    paired_serial a.invocation b.invocation (same_local same)
  obtain ⟨outA, runA, valueA, _⟩ := realize a left pathA resultA
  obtain ⟨outB, runB, valueB, _⟩ := realize b right pathB resultB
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
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_key_validate

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_, _, events, path, _, bound, functional, _⟩ :=
      paired_serial c.invocation c.invocation ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, run, result, grants⟩ := realize c env path functional
    exact ⟨out, events, run, bound, result,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ grants e hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, runA, runB, _, _, _⟩ :=
      scheduled_pair a b envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_key_validate
end Crypto.BlsKeyValidate.ARM64
