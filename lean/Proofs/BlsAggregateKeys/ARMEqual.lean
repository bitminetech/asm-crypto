import Proofs.BlsAggregateKeys.ARMSerial
import Proofs.BlsAggregateKeys.ARMPlatform

set_option maxRecDepth 23000
set_option maxHeartbeats 9000000

namespace Crypto.BlsAggregateKeys.ARM64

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

open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsFp12Mul.ARM64 (view_mem view_reg)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

def scopeAt (base : Address) (s : State) : BorrowScope where
  shared p := (⟨base,336⟩ : Region).Contains p ∨ (header s).region.Contains p ∨
    (oneLiteral base).Contains p ∨ addShared (addBase base) p ∨
    ∃ i, i < (header s).count ∧ validateShared base (keyView s i) p
  exclusive p := (layoutAt s).area.Contains p ∨ (output s).Contains p

structure Call (base : Address) where
  cpu : State
  pc : cpu.pc = base
  disjoint : ∀ p, (scopeAt base cpu).exclusive p → ¬(scopeAt base cpu).shared p
  invocation : Resources (view (scopeAt base cpu) cpu)

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := view (scopeAt base c.cpu) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = BlsAggregateKeys.status (list c.cpu)
  value : ∀ p, reference (list c.cpu) = .ok p → pointValue out.mem (output c.cpu).base = coordinates p
  failure : BlsAggregateKeys.status (list c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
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
    pointValue m (output c.cpu).base = pointValue n (output c.cpu).base :=
  point_agrees _ _ _ c.invocation.placed.dest same

private theorem header_eq {base : Address} (c : Call base) : header c.localCPU = header c.cpu := by
  simp only [header,Header.read,listBase,Call.localCPU,view_mem,view_reg,restricted_read64]

private theorem key_eq {base : Address} (c : Call base) : list c.localCPU = list c.cpu := by
  unfold list
  rw [header_eq]
  unfold Header.keys
  apply congrArg (fun f : Nat → EthLib.Cryptography.Bls.BLSPubkey => List.map f (List.range (header c.cpu).count))
  funext i
  simp only [Header.keyAt,readWords,Call.localCPU,view_mem,restricted_read64]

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
    change reference (list c.localCPU) = _
    rw [input,ok]
  · intro bad p hit
    have h := r.post.failure (by change status (list c.localCPU) ≠ _; rw [input];exact bad) p hit
    exact (mem p (.inr (.inr hit))).symm.trans
      ((view_owned_cells (scopeAt base c.cpu) full p (.inr hit)).symm.trans (h.trans (view_owned_cells (scopeAt base c.cpu) c.cpu p (.inr hit))))
  · intro p held offStack offOutput
    exact (mem p held).symm.trans (outside p (fun h => h.elim offStack offOutput))

private theorem same_local {base : Address} {a b : Call base} (same : Public a.cpu b.cpu) :
    Public a.localCPU b.localCPU :=
  ⟨same.pc,same.stack,same.input,same.output,
    (header_eq a).trans (same.layout.trans (header_eq b).symm),
    (key_eq a).trans (same.keys.trans (key_eq b).symm),same.link⟩

private theorem paired_local {base : Address} (a b : Call base) (same : Public a.cpu b.cpu) :
    ∃ u v e, LinkedExecution (imageAt base) a.localCPU e u ∧
      LinkedExecution (imageAt base) b.localCPU e v ∧ e.length ≤ instructionBound a.cpu ∧
      Result a.localCPU u ∧ Result b.localCPU v := by
  obtain ⟨u,v,e,x,y,n,f,g⟩ := paired_serial a.invocation b.invocation (same_local same)
  have pa : a.localCPU.pc = base := a.pc
  have pb : b.localCPU.pc = base := b.pc
  change LinkedExecution (imageAt a.localCPU.pc) a.localCPU e u at x
  change LinkedExecution (imageAt b.localCPU.pc) b.localCPU e v at y
  change e.length ≤ (list a.localCPU).length * roundBound + 64 at n
  rw [pa] at x
  rw [pb] at y
  rw [key_eq] at n
  exact ⟨u,v,e,x,y,n,f,g⟩

theorem scheduled_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : Public a.cpu b.cpu) :
    ∃ u v events, LinkedSchedule (imageAt base) left 0 a.cpu events u ∧
      LinkedSchedule (imageAt base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound a.cpu ∧ ScheduledResult a u ∧ ScheduledResult b v := by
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
  stepBound := fun c => instructionBound c.cpu
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => Public a.cpu b.cpu

namespace bls_aggregate_keys

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_,_,events,one,_,bound,result,_⟩ :=
      paired_local c c ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨out,run,result,grants⟩ := realize c env one result (path_platform one)
    exact ⟨out, events, run, bound, result,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ grants e hit⟩
  · intro base a b envA envB same _
    obtain ⟨outA, outB, events, runA, runB, _, _, _⟩ :=
      scheduled_pair a b envA envB same
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_aggregate_keys
end Crypto.BlsAggregateKeys.ARM64
