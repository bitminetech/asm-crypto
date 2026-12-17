import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVPointEntry
import Proofs.KzgComputeChallenge.RISCVValidateRun

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.PointEntry

open Crypto.Baseline (Address Region Authority CallAccess)
open Crypto.KzgValidateG1.RISCV64
open Crypto.Kzg.ComputeChallenge.RISCV64 (nested nested_holds)
open Crypto.BlsG1Uncompress.ARM64 (readMemoryBytes)
open Crypto.RISCV64.SailPort

variable {b : Buffers} {q : Request} {x : PointItem q} {stk : Region}
    {fixed : Region → Prop} {base : Address} {s u : Crypto.RISCV64.CPU}
    (h : PointEntry b q x stk fixed base s)
    (g : PointEntry b q x stk fixed base u)
    (space : Allocation b q stk fixed) (env : Crypto.RISCV64.MemorySchedule (ownership b stk fixed).protected) (tick : Nat)

include h in
theorem bytes : Crypto.BlsG1Uncompress.RISCV64.callerBytes s = x.bytes := by
  unfold Crypto.BlsG1Uncompress.RISCV64.callerBytes
  rw [h.input]
  apply Vector.ext
  intro j hj
  simp only [readMemoryBytes,Vector.getElem_ofFn]
  rw [x.read h.raw ⟨j,hj⟩]

include h g in
theorem same (sp : s.reg 2#5 = u.reg 2#5) (link : s.reg 1#5 = u.reg 1#5) :
    Crypto.BlsG1Uncompress.RISCV64.SamePublic s u :=
  ⟨sp,h.input.trans g.input.symm,h.point.trans g.point.symm,link,h.bytes.trans g.bytes.symm⟩

structure Run (m last : Machine) (events : List Crypto.KzgValidateG1.RISCV64.Event) (out : Crypto.RISCV64.CPU) : Prop where
  path : CheckedRun base s (nested env tick h.grants) m events last out
  bound : events.length ≤ instructionBound

section
variable {m last : Machine} {events : List Crypto.KzgValidateG1.RISCV64.Event} {out : Crypto.RISCV64.CPU}
    (run : Run h env tick m last events out)
include run

theorem allowed : ∀ e ∈ events, e.owned (ownership b stk fixed) :=
  fun e hit a seen => h.grants.widen (run.path.owned e hit a seen)

theorem accepted : out.reg 10#5 = 0 ↔ x.ok := by
  have st : out.reg 10#5 = Crypto.KzgValidateG1.status (Crypto.BlsG1Uncompress.RISCV64.callerBytes s) :=
    run.path.value.status
  rw [st,h.bytes,x.status]

theorem keeps (p : Address) (hit : (ownership b stk fixed).protected p)
    (away : ¬(scopeAt base s).exclusive p) :
    out.mem.cells p = s.mem.cells p := by
  apply run.path.run.caller_frame p (nested_holds env tick h.grants hit)
  exact fun e he a mem w => away ((run.path.owned e he a mem).2.1 p w)

include space in
theorem stable : b.Stable q s.mem out.mem := by
  apply space.stable h.frame (h.ready.temporary (.inl rfl)) _ h.ready
  intro p hit away
  rw [← h.output_area] at away
  exact (keeps h env tick run p hit away)

end

include space in
theorem paired (left right : Crypto.RISCV64.MemorySchedule (ownership b stk fixed).protected) (t k : Nat)
    (sp : s.reg 2#5 = u.reg 2#5) (link : s.reg 1#5 = u.reg 1#5)
    (ram : ∀ p, (ownership b stk fixed).protected p → RAMWindow p 1)
    {m n : Machine} (bm : ScalarBoard m) (bn : ScalarBoard n)
    (am : StateAgrees m s) (an : StateAgrees n u) :
    ∃ es f j a d, Run h left t m f es a ∧ Run g right k n j es d := by
  obtain ⟨es,f,j,a,d,bound,p,r⟩ := Crypto.KzgValidateG1.RISCV64.retire_pair
    (envS := nested left t h.grants) (envT := nested right k g.grants)
    h.pc g.pc (h.validation_resources space ram) (g.validation_resources space ram)
    (h.same g sp link) bm bn am an
  exact ⟨es,f,j,a,d,⟨p,bound⟩,⟨r,bound⟩⟩

#print axioms accepted
#print axioms stable
#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.PointEntry
