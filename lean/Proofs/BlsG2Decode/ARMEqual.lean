import Proofs.KzgFrPow.ARMFPCR
import Proofs.BlsG2Decode.PointFrame
import Proofs.BlsG2Decode.ARMSerial
import Proofs.BlsG1Mul.ARMLocalSchedule
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.BlsG2Uncompress.ARM64 (inputBytes inputBytes_view readWords_view)

def wrapperRegion (base : Address) : Region := ⟨base, 296⟩

def scopeAt (base : Address) (s : State) : BorrowScope where
  shared p :=
    (BlsG2Uncompress.ARM64.input s).Contains p ∨
    (wrapperRegion base).Contains p ∨
    (∃ i, (BlsG2Uncompress.ARM64.codeArea (parserBase base) i).Contains p) ∨
    (∃ k, (BlsG2Uncompress.ARM64.literalArea (parserBase base) k).Contains p) ∨
    (∃ i, (BlsG2InSubgroup.ARM64.imageRegion (subgroupBase base) i).Contains p) ∨
    BlsG2InSubgroup.ARM64.constants (subgroupBase base) p
  exclusive p := (stack s).Contains p ∨ (outputPoint s).Contains p

structure Call (base : Address) where
  cpu : State
  invocation : SerialResources base (view (scopeAt base cpu) cpu)
  alignedOutput : (outputPoint cpu).base.toNat % 8 = 0
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0

noncomputable def Call.localCPU {base : Address} (c : Call base) : State := view (scopeAt base c.cpu) c.cpu

def Call.Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure Result {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = BlsG2Decode.status (inputBytes c.cpu)
  output : ∀ p, BlsG2Decode.reference (inputBytes c.cpu) = some p →
    BlsG2Double.readPoint out.mem (outputPoint c.cpu).base = p
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬ (stack c.cpu).Contains p →
    (BlsG2Decode.reference (inputBytes c.cpu) = none ∨ ¬ (outputPoint c.cpu).Contains p) →
    out.mem.cells p = c.cpu.mem.cells p
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0

private theorem output_agrees {base : Address} (c : Call base) {m n : Arm64.Memory}
    (same : ∀ p, (scopeAt base c.cpu).protected p → m.cells p = n.cells p) :
    BlsG2Double.readPoint m (outputPoint c.cpu).base =
      BlsG2Double.readPoint n (outputPoint c.cpu).base := by
  exact point_frame c.invocation.outputValid (fun p held => same p (.inr (.inr held)))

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
  have reg (x : Arm64.Reg) : out.readReg64 x = full.readReg64 x := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 x) cpu).symm
  rw [localOut] at r
  have platform := r.platform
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
    simpa only [BlsG2Double.readPoint, BlsFp6Neg.readFp2, view_mem, readWords_view] using written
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

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

def ImageSchedule {base : Address} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (imageAt base) env 0 c.cpu events out ∧
    ∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩

theorem scheduled_fpcr {base : Address} (c : Call base) (env : c.Environment)
    {events : List InstructionObservation} {out : State}
    (path : LinkedSchedule (imageAt base) env 0 c.cpu events out) (fpcr : BitVec 32) :
    FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule path fpcr

#print axioms scheduled_fpcr
#print axioms Crypto.Kzg.FrPow.ARM64.FramedSchedule.preservesFPCR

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
  scheduled := fun {_} c env events out => ImageSchedule c env events out
  costed := fun {_} c env _ events out cost =>
    ImageSchedule c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g2_decode

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun path => path.1)
  · intro base c env
    obtain ⟨_, _, events, path, _, bound, functional, _⟩ :=
      paired_serial c.invocation c.invocation ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, run, result, grants⟩ := realize c env path functional
    exact ⟨out, events, ⟨run, scheduled_fpcr c env run⟩, bound, result,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ grants e hit⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, left, right, _, resultA, resultB⟩ :=
      paired_serial a.invocation b.invocation (same_local same)
    obtain ⟨outA, runA, _, _⟩ := realize a envA left resultA
    obtain ⟨outB, runB, _, _⟩ := realize b envB right resultB
    exact ⟨outA, outB, events, events.length, ⟨⟨runA, scheduled_fpcr a envA runA⟩, rfl⟩,
      ⟨⟨runB, scheduled_fpcr b envB runB⟩, rfl⟩⟩


end bls_g2_decode

#print axioms bls_g2_decode.equal

end Crypto.BlsG2Decode.ARM64
