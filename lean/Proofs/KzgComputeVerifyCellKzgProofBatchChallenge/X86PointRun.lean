import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86PointEntry
import Proofs.KzgComputeChallenge.X86ValidateRun

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.PointEntry

open Crypto.X86_64 (byteView)
open Crypto.Baseline (Address Region Authority CallAccess)
open Crypto.KzgValidateG1.X86_64
open Crypto.Kzg.ComputeChallenge.X86_64 (nested nested_holds)
open Crypto.BlsG1Uncompress.ARM64 (readMemoryBytes)
open Crypto.Kzg.ComputeCells.X86_64 (linked_keeps)

variable {b : Buffers} {q : Request} {x : PointItem q} {stk : Region}
    {fixed : Region → Prop} {base : Address} {adx : Bool} {auth other : Authority} {s u : X86.Cpu}
    (h : PointEntry b q x stk fixed base adx auth s)
    (g : PointEntry b q x stk fixed base adx other u)
    (space : Allocation b q stk fixed) (env : Crypto.X86_64.Environment (ownership b stk fixed)) (tick : Nat)

include h in
theorem bytes : Crypto.BlsG1Uncompress.X86_64.callerEncoded s = x.bytes := by
  unfold Crypto.BlsG1Uncompress.X86_64.callerEncoded
  rw [h.input]
  apply Vector.ext
  intro j hj
  simp only [readMemoryBytes,Vector.getElem_ofFn]
  rw [x.read h.raw ⟨j,hj⟩]

include h g in
theorem same (sp : s.regs.get .rsp = u.regs.get .rsp) (link : s.mem.readSize .q (s.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp)) :
    Crypto.BlsKeyValidatePoint.X86_64.SamePublic s u :=
  ⟨sp,h.input.trans g.input.symm,h.point.trans g.point.symm,link,h.bytes.trans g.bytes.symm⟩

def child : (h.validationCall space).Environment :=
  nested env tick h.grants

structure Run (events : List Crypto.X86_64.Event) (out : X86.Cpu) : Prop where
  path : Scheduled (h.validationCall space) (h.child space env tick) events out
  bound : events.length ≤ instructionBound adx
  result : CallerResult (h.validationCall space) out
  rights : ∀ e ∈ events, CallAccess (scopeAt adx base s) (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2)

section
variable  {events : List Crypto.X86_64.Event} {out : X86.Cpu}
    (run : Run h space env tick events out)
include run

theorem allowed : ∀ e ∈ events, CallAccess (ownership b stk fixed) (Crypto.X86_64.ReportedAccess e.1 e.2.1 e.2.2) :=
  fun e hit => h.grants.widen (run.rights e hit)

theorem accepted : out.regs.get .rax = 0 ↔ x.ok := by
  have st : out.regs.get .rax = Crypto.KzgValidateG1.status (Crypto.BlsG1Uncompress.X86_64.callerEncoded s) :=
    run.result.status
  rw [st,h.bytes,x.status]

theorem keeps (p : Address) (hit : (ownership b stk fixed).protected p)
    (away : ¬(scopeAt adx base s).exclusive p) :
    out.mem.read p = s.mem.read p := by
  apply linked_keeps run.path.1 (nested_holds env tick h.grants hit)
  exact fun e he w => away ((run.rights e he).2.1 p w)
theorem stable : b.Stable q (byteView s.mem) (byteView out.mem) := by
  apply space.stable h.frame (h.ready.temporary (.inl rfl)) _ h.ready
  intro p hit away
  rw [← h.output_area] at away
  exact Crypto.BlsKeyValidatePoint.X86_64.byteView_cells (keeps h space env tick run p hit away)

end

theorem paired (left right : Crypto.X86_64.Environment (ownership b stk fixed)) (t k : Nat)
    (sp : s.regs.get .rsp = u.regs.get .rsp) (link : s.mem.readSize .q (s.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp))
    : ∃ es a d, Run h space left t es a ∧ Run g space right k es d := by
  obtain ⟨a,d,es,p,r,bound,ra,rd,aa,ad⟩ := Crypto.KzgValidateG1.X86_64.validation_pair
    (h.validationCall space) (g.validationCall space) (h.child space left t) (g.child space right k)
    ⟨rfl,h.same g sp link⟩
  exact ⟨es,a,d,⟨p,bound,ra,aa⟩,⟨r,bound,rd,ad⟩⟩

#print axioms accepted
#print axioms stable
#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.PointEntry
