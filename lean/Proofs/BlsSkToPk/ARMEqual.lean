import Proofs.BlsSkToPk.ARMSerial
import Proofs.BlsSkToPk.ARMPlatform

set_option maxRecDepth 23000
set_option maxHeartbeats 9000000

namespace Crypto.BlsSkToPk.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Compress.ARM64 (platform_of_view)

structure Call (base : Address) where
  cpu : State
  invocation : Resources base (view (scopeAt base cpu) cpu)

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := view (scopeAt base c.cpu) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = BlsSkToPk.status (key c.cpu)
  value : ∀ bytes, reference (key c.cpu) = some bytes → (readWords out.mem (output c.cpu).base).bytes = bytes
  failure : BlsSkToPk.status (key c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(layoutAt c.cpu).area.Contains p →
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
    readWords m (output c.cpu).base = readWords n (output c.cpu).base :=
  words_of_same_cells _ c.invocation.outputValid (by decide : 48 ≤ 48) same

private theorem key_eq {base : Address} (c : Call base) : key c.localCPU = key c.cpu := by
  apply digest_on _ c.invocation.inputValid
  intro p hit
  change (BlsFp6Mul.RISCV64.restrictMem (scopeAt base c.cpu) c.cpu.mem).read8 p = _
  simp [Arm64.Memory.read8,BlsFp6Mul.RISCV64.restrictMem]
  cases c.cpu.mem.cells p <;> rfl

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
  have input := key_eq c
  refine ⟨out, scheduled, ⟨(reg .x0).trans (r.status.trans (congrArg status input)), ?_, ?_, ?_,
    (congrArg State.pc cpu).symm.trans r.pc, (congrArg State.sp cpu).symm.trans r.stackRestored,
    (congrArg State.status cpu).symm.trans r.live, fun i => (reg _).trans (r.saved i),
    ⟨(reg .x18).trans (platform.regs 18#5 (by decide)),
      (congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩⟩, grants⟩
  · intro bytes ok
    have eq := output_cells (m := out.mem) (n := full.mem) c (fun p hit => (mem p (.inr (.inr hit))).symm)
    have kept := output_cells c (fun p hit => view_owned_cells (scopeAt base c.cpu) full p (.inr hit))
    rw [eq,←kept]
    apply r.post.value
    change reference (key c.localCPU) = _
    rw [input,ok]
  · intro bad p hit
    have h := r.post.failure (by change status (key c.localCPU) ≠ _; rw [input];exact bad) p hit
    exact (mem p (.inr (.inr hit))).symm.trans
      ((view_owned_cells (scopeAt base c.cpu) full p (.inr hit)).symm.trans (h.trans (view_owned_cells (scopeAt base c.cpu) c.cpu p (.inr hit))))
  · intro p held offStack offOutput
    exact (mem p held).symm.trans (outside p (fun h => h.elim offStack offOutput))

private theorem same_local {base : Address} {a b : Call base} (same : SamePublic a.cpu b.cpu) :
    SamePublic a.localCPU b.localCPU :=
  ⟨same.stack, same.input, same.output, same.link,
    (congrArg status (key_eq a)).trans (same.decision.trans (congrArg status (key_eq b)).symm)⟩

theorem scheduled_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : SamePublic a.cpu b.cpu) :
    ∃ u v events, LinkedSchedule (imageAt base) left 0 a.cpu events u ∧
      LinkedSchedule (imageAt base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound ∧ ScheduledResult a u ∧ ScheduledResult b v := by
  obtain ⟨_, _, events, one, two, bound⟩ :=
    paired_serial a.invocation b.invocation (same_local same)
  obtain ⟨outA, runA, valueA, _⟩ := realize a left one.path one.result one.platform
  obtain ⟨outB, runB, valueB, _⟩ := realize b right two.path two.result two.platform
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

namespace bls_sk_to_pk

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_, _, events, one, _, bound⟩ :=
      paired_serial c.invocation c.invocation ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, run, result, grants⟩ := realize c env one.path one.result one.platform
    exact ⟨out, events, run, bound, result,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ grants e hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, runA, runB, _, _, _⟩ :=
      scheduled_pair a b envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_sk_to_pk
end Crypto.BlsSkToPk.ARM64
