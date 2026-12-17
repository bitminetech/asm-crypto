import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMPointEntry
import Proofs.KzgComputeChallenge.ARMValidateRun

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.PointEntry

open Crypto.Baseline (Address Region Authority CallAccess)
open Crypto.KzgValidateG1.ARM64 hiding Address
open Crypto.Kzg.ComputeChallenge.ARM64 (nested nested_holds)
open Crypto.BlsG1Uncompress.ARM64 (readMemoryBytes)
open Crypto.Kzg.ComputeCells.ARM64 (linked_keeps)

variable {b : Buffers} {q : Request} {x : PointItem q} {stk : Region}
    {fixed : Region → Prop} {base : Address} {s u : Arm64.State}
    (h : PointEntry b q x stk fixed base s)
    (g : PointEntry b q x stk fixed base u)
    (space : Allocation b q stk fixed) (env : Crypto.ARM64.Imported.BorrowEnvironment (ownership b stk fixed) (fun _ => True)) (tick : Nat)

include h in
theorem bytes : Crypto.BlsG1Uncompress.ARM64.inputBytes s = x.bytes := by
  unfold Crypto.BlsG1Uncompress.ARM64.inputBytes
  rw [Crypto.BlsG1Uncompress.ARM64.read_word_bytes,h.input_area]
  apply Vector.ext
  intro j hj
  simp only [readMemoryBytes,Vector.getElem_ofFn]
  rw [x.read h.raw ⟨j,hj⟩]

include h g in
theorem same (sp : s.sp = u.sp) (link : s.readReg64 .lr = u.readReg64 .lr) :
    Crypto.BlsKeyValidatePoint.ARM64.SamePublic s u :=
  ⟨sp,h.input.trans g.input.symm,h.point.trans g.point.symm,link,h.bytes.trans g.bytes.symm⟩

def child : (h.validationCall space).Environment :=
  nested env tick h.grants

structure Run (events : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State) : Prop where
  path : Crypto.ARM64.Linked.LinkedSchedule (imageAt base) (h.child space env tick) 0 s events out
  bound : events.length ≤ instructionBound
  result : Result (h.validationCall space) out
  rights : ∀ e ∈ events, CallAccess (scopeAt base s) (Crypto.ARM64.Imported.observedAccessEvent e)

section
variable  {events : List Crypto.ARM64.Imported.InstructionObservation} {out : Arm64.State}
    (run : Run h space env tick events out)
include run

theorem allowed : ∀ e ∈ events, CallAccess (ownership b stk fixed) (Crypto.ARM64.Imported.observedAccessEvent e) :=
  fun e hit => h.grants.widen (run.rights e hit)

theorem accepted : out.readReg64 .x0 = 0 ↔ x.ok := by
  have st : out.readReg64 .x0 = Crypto.KzgValidateG1.status (Crypto.BlsG1Uncompress.ARM64.inputBytes s) :=
    run.result.status
  rw [st,h.bytes,x.status]

theorem keeps (p : Address) (hit : (ownership b stk fixed).protected p)
    (away : ¬(scopeAt base s).exclusive p) :
    out.mem.cells p = s.mem.cells p := by
  apply linked_keeps run.path (nested_holds env tick h.grants hit)
  exact fun e he w => away ((run.rights e he).2.1 p w)
theorem stable : b.Stable q s.mem out.mem := by
  apply space.stable h.frame (h.ready.temporary (.inl rfl)) _ h.ready
  intro p hit away
  rw [← h.output_area] at away
  exact (keeps h space env tick run p hit away)

end

theorem paired (left right : Crypto.ARM64.Imported.BorrowEnvironment (ownership b stk fixed) (fun _ => True)) (t k : Nat)
    (sp : s.sp = u.sp) (link : s.readReg64 .lr = u.readReg64 .lr)
    : ∃ es a d, Run h space left t es a ∧ Run g space right k es d := by
  obtain ⟨a,d,es,p,r,bound,ra,rd,aa,ad⟩ := Crypto.KzgValidateG1.ARM64.validation_pair
    (h.validationCall space) (g.validationCall space) (h.child space left t) (g.child space right k)
    (h.same g sp link)
  exact ⟨es,a,d,⟨p,bound,ra,aa⟩,⟨r,bound,rd,ad⟩⟩

#print axioms accepted
#print axioms stable
#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.PointEntry
