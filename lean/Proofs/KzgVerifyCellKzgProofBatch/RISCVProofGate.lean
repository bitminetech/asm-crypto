import Proofs.KzgVerifyCellKzgProofBatch.RISCVProofVisit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
open Entrance.Blocks (Context Installed Path)
open Entrance.Rows
open Entrance (stack)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch after)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (instructionBound scopeAt Event)
open Crypto.BlsMillerLoop (Stack)
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.RISCV64.SailPort

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

structure Post (c : Context) (_t s : CPU) : Prop where
  image : Installed c s

theorem Visit.gate {env m test args body f} (h : Visit c l v t p ys ps s env m test args body f u) (a : Post c t (after (row l v ps.length) c (tested .proofs s) u))
    {ok : Bool} (status : u.reg 10 = if ok then 0 else 5) : Return c .proofs ok (after (row l v ps.length) c (tested .proofs s) u) :=
  h.segment.gate (ok := ok) a.image status

theorem Visit.advance {env m test args body f} (h : Visit c l v t p ys ps s env m test args body f u) (a : Post c t (after (row l v ps.length) c (tested .proofs s) u))
    (zero : u.reg 10 = 0) (checked : Checked l v p ys (ps ++ [y]) (after (row l v ps.length) c (tested .proofs s) u).mem) :
    Passage c .proofs (after (row l v ps.length) c (tested .proofs s) u) ∧ Here c l v t p ys (ps ++ [y]) (following .proofs (after (row l v ps.length) c (tested .proofs s) u)) := by
  have go := (h.gate a (ok := true) zero).passage (by decide)
  refine ⟨go,?_,?_,checked.frame h.state.table.room (go.frame h.state)⟩
  · rw [List.length_append,List.length_singleton]
    exact go.state h.state
  · rw [List.length_append,List.length_singleton]
    exact go.cursor h.state h.invoke.lt

theorem Visit.reject {env m test args body f} (h : Visit c l v t p ys ps s env m test args body f u) (a : Post c t (after (row l v ps.length) c (tested .proofs s) u))
    (bad : u.reg 10 = 5) : Reject c true (after (row l v ps.length) c (tested .proofs s) u) :=
  ⟨h.gate a (ok := false) bad⟩

theorem Visit.decidePair {q : CPU} {env m test args body f envT n j}
    (h : Visit c l v t p ys ps s env m test args body f u) (g : Visit c l v w p ys ps z envT n test args body j q)
    (a : Post c t (after (row l v ps.length) c (tested .proofs s) u)) (b : Post c w (after (row l v ps.length) c (tested .proofs z) q)) :
    (∃ y, Passage c .proofs (after (row l v ps.length) c (tested .proofs s) u) ∧ Passage c .proofs (after (row l v ps.length) c (tested .proofs z) q) ∧
      Here c l v t p ys (ps ++ [y]) (following .proofs (after (row l v ps.length) c (tested .proofs s) u)) ∧
      Here c l v w p ys (ps ++ [y]) (following .proofs (after (row l v ps.length) c (tested .proofs z) q))) ∨
    (Reject c true (after (row l v ps.length) c (tested .proofs s) u) ∧ Reject c true (after (row l v ps.length) c (tested .proofs z) q) ∧ reference v = (14,none)) := by
  cases raw : validateKzgG1Point
      (v.proofs[ps.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.proofs.symm)) with
  | error e =>
    obtain ⟨bad,err⟩ := h.failure raw
    exact .inr ⟨h.reject a bad,g.reject b (g.failure raw).1,err⟩
  | ok point =>
    let y : KZGProof := ⟨v.proofs[ps.length]'(h.invoke.lt.trans_eq h.invoke.here.state.table.room.ready.proofs.symm)⟩
    obtain ⟨zero,left⟩ := h.success (y := y) rfl raw
    obtain ⟨zero',right⟩ := g.success (y := y) rfl raw
    obtain ⟨first,l⟩ := h.advance a zero left
    obtain ⟨second,r⟩ := g.advance b zero' right
    exact .inl ⟨y,first,second,l,r⟩

#print axioms Visit.gate
#print axioms Visit.advance
#print axioms Visit.reject
#print axioms Visit.decidePair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Proofs
