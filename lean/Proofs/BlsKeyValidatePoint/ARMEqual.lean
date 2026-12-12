import Proofs.BlsKeyValidatePoint.ARMSerial
import Proofs.BlsG1Mul.ARMLocalSchedule
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsG1Double.ARM64 (protectedRegister)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned view_point)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes inputBytes_view words_of_same_cells)

def wrapperRegion (base : Address) : Region := ⟨base, 276⟩

def scopeAt (base : Address) (s : State) : BorrowScope where
  shared p :=
    (BlsG1Uncompress.ARM64.input s).Contains p ∨
    (wrapperRegion base).Contains p ∨
    (∃ i, (BlsG1Uncompress.ARM64.codeArea (parserBase base) i).Contains p) ∨
    (∃ k, (BlsG1Uncompress.ARM64.literalArea (parserBase base) k).Contains p) ∨
    (∃ i, (BlsG1InSubgroup.ARM64.codeRegion (subgroupBase base) i).Contains p) ∨
    (∃ i, (codeFootprint base i).Contains p) ∨
    (∃ op, (DoublePool base op).Contains p) ∨
    (∃ op, (AddPool base op).Contains p) ∨
    (OnePool base).Contains p ∨ (ProductPool base).Contains p ∨ (SumPool base).Contains p ∨
    (BlsG1InSubgroup.ARM64.betaLiteral (subgroupBase base)).Contains p ∨
    (BlsG1InSubgroup.ARM64.scalarLiteral (subgroupBase base)).Contains p
  exclusive p := (stack s).Contains p ∨ (outputPoint s).Contains p

structure Call (base : Address) where
  cpu : State
  invocation : SerialResources base (view (scopeAt base cpu) cpu)
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := view (scopeAt base c.cpu) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure Result {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = BlsKeyValidatePoint.status (inputBytes c.cpu)
  output : ∀ p, BlsKeyValidatePoint.reference (inputBytes c.cpu) = some p →
    BlsG1Double.readPoint out.mem (outputPoint c.cpu).base = p
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬ (stack c.cpu).Contains p →
    (BlsKeyValidatePoint.reference (inputBytes c.cpu) = none ∨ ¬ (outputPoint c.cpu).Contains p) →
    out.mem.cells p = c.cpu.mem.cells p
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0

private theorem output_agrees {base : Address} (c : Call base) {m n : Arm64.Memory}
    (same : ∀ p, (scopeAt base c.cpu).protected p → m.cells p = n.cells p) :
    BlsG1Double.readPoint m (outputPoint c.cpu).base =
      BlsG1Double.readPoint n (outputPoint c.cpu).base := by
  have valid : (outputPoint c.cpu).Valid := c.invocation.outputValid
  have words (offset : Nat) (fits : offset + 48 ≤ 144) :
      BlsFpNeg.ARM64.readWords m ((outputPoint c.cpu).base + BitVec.ofNat 64 offset) =
        BlsFpNeg.ARM64.readWords n ((outputPoint c.cpu).base + BitVec.ofNat 64 offset) :=
    words_of_same_cells (regionSlice (outputPoint c.cpu) offset 48)
      (regionSlice_valid _ _ _ valid fits) (Nat.le_refl _)
      (fun p hit => same p (.inr (.inr (regionSlice_inside _ _ _ valid fits p hit))))
  have first := words 0 (by decide)
  simp only [BitVec.add_zero] at first
  simp only [BlsG1Double.readPoint, first, words 48 (by decide), words 96 (by decide)]

private theorem view_owned_cells (scope : BorrowScope) (s : State) (p : Address)
    (owned : scope.exclusive p) : (view scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm, show scope.protected p from .inr owned,
    owned]

private theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {u : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.localCPU events u) (r : SerialResult c.localCPU u) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  have grants := path.borrowed_accesses (view_scoped (scopeAt base c.cpu) c.cpu.mem)
  obtain ⟨full, fullPath, localOut, outside⟩ := restore_linked_path path c.cpu rfl
  obtain ⟨out, scheduled, cpu, mem⟩ := scheduled_owned fullPath grants env 0 c.cpu rfl (fun _ _ => rfl)
  have platform := path_platform fullPath
  have reg (x : Arm64.Reg) : out.readReg64 x = full.readReg64 x := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 x) cpu).symm
  rw [localOut] at r
  have input : inputBytes c.localCPU = inputBytes c.cpu := inputBytes_view _ _
  refine ⟨out, scheduled, ⟨(reg .x0).trans (input ▸ r.status), ?_, ?_,
      (congrArg State.pc cpu).symm.trans r.pc, (congrArg State.sp cpu).symm.trans r.stackRestored,
      (congrArg State.status cpu).symm.trans r.live, fun i => (reg _).trans (r.saved i),
      ⟨(reg .x18).trans (platform.regs 18#5 (by decide)),
        (congrArg State.vregs cpu).symm.trans platform.vectors,
        (congrArg State.fpsr cpu).symm.trans platform.fpsr,
        (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩⟩, grants⟩
  · intro p success
    have written := r.output p (input.symm ▸ success)
    rw [output_agrees c (fun a held => (mem a held).symm)]
    exact (view_point (scopeAt base c.cpu) full (outputPoint c.cpu).base).symm.trans written
  · intro p protectedByte offStack allowed
    apply (mem p protectedByte).symm.trans
    by_cases owned : (scopeAt base c.cpu).exclusive p
    · have framed := r.frame p offStack (input.symm ▸ allowed)
      change (view (scopeAt base c.cpu) full).mem.cells p =
        (view (scopeAt base c.cpu) c.cpu).mem.cells p at framed
      rwa [view_owned_cells _ _ _ owned, view_owned_cells _ _ _ owned] at framed
    · exact outside p owned

private theorem same_local {base : Address} {a b : Call base} (same : SamePublic a.cpu b.cpu) :
    SamePublic a.localCPU b.localCPU :=
  ⟨same.stack, same.input, same.output, same.link, (inputBytes_view _ _).trans (same.bytes.trans (inputBytes_view _ _).symm)⟩

theorem scheduled_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : SamePublic a.cpu b.cpu) :
    ∃ u v events, LinkedSchedule (imageAt base) left 0 a.cpu events u ∧
      LinkedSchedule (imageAt base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound ∧ Result a u ∧ Result b v := by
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
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env events out => LinkedSchedule (imageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_key_validate_point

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

end bls_key_validate_point
end Crypto.BlsKeyValidatePoint.ARM64
