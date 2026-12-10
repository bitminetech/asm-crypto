import Proofs.BlsG1InSubgroup.ARMReboundSerial
import Proofs.BlsG1InSubgroup.ARMPlatform
import Proofs.HMACSHA256.BorrowedNative
import Reference.BlsG1InSubgroup

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells savedRegister)
open Crypto.BlsG1Double.ARM64 (protectedRegister)
open Crypto.BlsG1Add.ARM64 (boolWord)
open EthLib.Cryptography.Bls (G1)

def codeRegion (base : Word) (image : ImageKind) : Region :=
  ⟨(wrapperImageAt base image).base,(wrapperImageAt base image).code.length⟩

def scopeAt (base : Word) (s : State) : BorrowScope where
  shared p :=
    (∃ image, (codeRegion base image).Contains p) ∨
    (scalarLiteral base).Contains p ∨ (betaLiteral base).Contains p ∨
    (BlsFpMul.ARM64.StandardCall.modulusRegion (productBase base)).Contains p ∨
    (BlsFpAdd.ARM64.Standard.modulusRegion (sumBase base)).Contains p ∨
    (∃ op, (BlsG1Add.Standard.ARM64.constantPool (BlsG1Mul.ARM64.Standard.addBase (scalarBase base)) op).Contains p) ∨
    (BlsG1Add.Standard.ARM64.onePool (BlsG1Mul.ARM64.Standard.addBase (scalarBase base))).Contains p ∨
    (∃ op, (BlsG1Double.Standard.ARM64.constantPool (BlsG1Mul.ARM64.Standard.doubleBase (scalarBase base)) op).Contains p) ∨
    (originalPoint s).Contains p
  exclusive p := (resultRegion s).Contains p ∨ (fullStack s).Contains p

structure Call (base : Word) where
  cpu : State
  invocation : InitialResources base cpu
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0

structure SamePublic (a b : State) : Prop where
  stack : a.sp = b.sp
  input : a.readReg64 .x0 = b.readReg64 .x0
  output : a.readReg64 .x1 = b.readReg64 .x1
  link : a.readReg64 .lr = b.readReg64 .lr

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure Result {base : Word} (c : Call base) (out : State) : Prop where
  reply : out.mem.read64 (c.cpu.readReg64 .x1) = boolWord (BlsG1InSubgroup.reference (BlsG1Double.readPoint c.cpu.mem (c.cpu.readReg64 .x0)))
  status : out.readReg64 .x0 = 0#64
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem lift_result {base : Word} (c : Call base) {u out : State}
    (cpu : CPUProjection u = CPUProjection out)
    (mem : SameCellsOn (scopeAt base c.cpu).protected u.mem out.mem)
    (r : SerialResult c.cpu u)
    (platform : Crypto.AES128CTR.ARM64.RegisterFrame protectedRegister c.cpu u) : Result c out := by
  have reg (x : Arm64.Reg) : out.readReg64 x = u.readReg64 x := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 x) cpu).symm
  have reply : out.mem.read64 (c.cpu.readReg64 .x1) = u.mem.read64 (c.cpu.readReg64 .x1) := by
    apply read64_eq_of_cells
    intro i
    apply Eq.symm
    apply mem
    apply Or.inr
    apply Or.inl
    exact caller_region_contains_offset (resultRegion c.cpu) c.invocation.resultValid _ i.isLt
  refine ⟨reply.trans r.reply,(reg .x0).trans r.status,(congrArg State.pc cpu).symm.trans r.pc,
    (congrArg State.sp cpu).symm.trans r.stack,(congrArg State.status cpu).symm.trans r.live,
    fun i => (reg _).trans (r.saved i),
    ⟨(reg .x18).trans (platform.regs 18#5 (by decide)),
      (congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩,?_⟩
  intro p protectedByte notOwned
  exact (mem p protectedByte).symm.trans (r.frame p (fun h => notOwned (.inr h)) (fun h => notOwned (.inl h)))

private theorem run_call {base : Word} (c : Call base) (env : c.Environment)
    {u : State} {events : List InstructionObservation}
    (path : LinkedExecution (wrapperImageAt base) c.cpu events u) (r : SerialResult c.cpu u) :
    ∃ out, LinkedSchedule (wrapperImageAt base) env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, schedule, cpu, mem⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out,schedule,lift_result c cpu mem r (family_platform path),path.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt _ c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => reboundCount
  scheduled := fun {base} c env events out => LinkedSchedule (wrapperImageAt base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (wrapperImageAt base) env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g1_in_subgroup

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨u,_,events,count,run,_,result,_⟩ :=
      rebound_serial c.invocation c.invocation rfl rfl rfl rfl
    obtain ⟨out,schedule,refined,grants⟩ := run_call c env run result
    exact ⟨out,events,schedule,count.le,refined,
      fun e he h present => (List.mem_singleton.mp present).symm ▸ grants e he⟩
  · intro base a b envA envB same _
    obtain ⟨u,v,events,_,pathA,pathB,refA,refB⟩ :=
      rebound_serial a.invocation b.invocation same.stack same.input same.output same.link
    obtain ⟨outA,runA,_,_⟩ := run_call a envA pathA refA
    obtain ⟨outB,runB,_,_⟩ := run_call b envB pathB refB
    exact ⟨outA,outB,events,events.length,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g1_in_subgroup
end Crypto.BlsG1InSubgroup.ARM64
