import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIterations
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

namespace IndexMark
variable {x y : Point} {result : Option (Fin q.n)}

theorem follow (a : Active r x) (h : Run a.context tick es result u) :
    ∃ y, Segment r tick x es y ∧ Active r y ∧ HeldFrame r.start b x.cpu y.cpu ∧
      Working y.cpu b q q.m ∧ Located base (terminal result) y.cpu := by
  have done := h.finished
  obtain ⟨y,eq,path,ok⟩ := a.step h.path h.allowed
  refine ⟨y,path,⟨ok,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · rw [eq,done.stack,a.level]
  · rw [eq]
    exact fun p hit => done.held p (.inr (.inl (r.entry.spill_inside p hit)))
  · rw [eq]
    exact fun p hit => done.held p (.inr (.inr (.inr hit)))
  · rw [eq];exact ⟨done.gp,done.tp⟩
  · rw [eq];exact done.work
  · rw [eq];exact done.site

theorem both (level : r.top = d.top) (ta tb : Nat)
    (a : Active r x) (c : Active d y)
    (left : Start base b q 0 x.cpu) (right : Start base b q 0 y.cpu) :
    ∃ u v es result, Segment r ta x es u ∧ Segment d tb y es v ∧
      Active r u ∧ Active d v ∧ HeldFrame r.start b x.cpu u.cpu ∧ HeldFrame d.start b y.cpu v.cpu ∧
      Scanned q.indexOK result ∧ Working u.cpu b q q.m ∧ Working v.cpu b q q.m ∧
      Located base (terminal result) u.cpu ∧ Located base (terminal result) v.cpu ∧
      es.length ≤ (q.n * 3 + 1) * 32 := by
  obtain ⟨p,z,labels,result,one,two,verdict,stop,finish,bound⟩ :=
    pair left right
  obtain ⟨u,h⟩ := IndexMark.run a.context ta left.1.data.ready.toValid one stop bound
  obtain ⟨v,g⟩ := IndexMark.run c.context tb right.1.data.ready.toValid two finish bound
  have sp := a.level.trans (level.trans c.level.symm)
  rw [sp] at h
  obtain ⟨l,first,act,held,work,loc⟩ := follow a h
  obtain ⟨o,last,ok,kept,data,pc⟩ := follow c g
  exact ⟨l,o,_,result,first,last,act,ok,held,kept,verdict,work,data,loc,pc,h.bound⟩

#print axioms follow
#print axioms both
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
