import Proofs.KzgVerifyCellKzgProofBatch.X86ProofVisit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Proofs
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof validateKzgG1Point)
open ProofRows (Checked row)
open Validate (Start Segment target launch)
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open Crypto.KzgValidateG1.X86_64 (instructionBound)
open Crypto.BlsMillerLoop (Stack)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {y : KZGProof}

structure Post (c : Context) (t s : Cpu) : Prop where
  image : Installed c s
  dest : canonical (s.rip + delta .proofs) = true
  branch : Grants c .proofs .resultTest s
  start : canonical (c.base + 640#64) = true
  stop : canonical (c.base + 693#64) = true
  loop : BackAllowed c (stack t) .proofs
  test : TestAllowed c (stack t) .proofs
  target : canonical (c.base + 2327#64) = true
  report : Edge.Grants c (.reject true) (gated .proofs s)

theorem Visit.gate {test args body} (h : Visit c l v t p ys ps s test args body u) (a : Post c t u)
    {ok : Bool} (status : u.regs.get .rax = if ok then 0 else 5) : Return c .proofs ok u :=
  h.segment.gate (ok := ok) a.image a.dest a.branch status

theorem Visit.advance {test args body} (h : Visit c l v t p ys ps s test args body u) (a : Post c t u)
    (zero : u.regs.get .rax = 0) (checked : Checked l v p ys (ps ++ [y]) (byteView u.mem)) :
    Passage c .proofs u ∧ Here c l v t p ys (ps ++ [y]) (following .proofs u) := by
  have go := (h.gate a (ok := true) zero).passage (by decide) h.state.bind.sp a.start a.loop
  refine ⟨go,?_,?_,checked.frame h.state.table.room (go.frame h.state)⟩
  · rw [List.length_append,List.length_singleton]
    exact go.state h.state
  · rw [List.length_append,List.length_singleton]
    exact go.cursor h.state h.invoke.lt a.stop a.test

theorem Visit.reject {test args body} (h : Visit c l v t p ys ps s test args body u) (a : Post c t u)
    (bad : u.regs.get .rax = 5) : Reject c true u :=
  ⟨h.gate a (ok := false) bad,a.target,a.report⟩

theorem Visit.decidePair {q : Cpu} {test args body}
    (h : Visit c l v t p ys ps s test args body u) (g : Visit c l v w p ys ps z test args body q)
    (a : Post c t u) (b : Post c w q) :
    (∃ y, Passage c .proofs u ∧ Passage c .proofs q ∧
      Here c l v t p ys (ps ++ [y]) (following .proofs u) ∧
      Here c l v w p ys (ps ++ [y]) (following .proofs q)) ∨
    (Reject c true u ∧ Reject c true q ∧ reference v = (14,none)) := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Proofs
