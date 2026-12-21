import Proofs.KzgVerifyCellKzgProofBatch.X86CellVisit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Cells
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked)
open Parse (child target Start ParserGrant)
open Crypto.Kzg.BlobToPoly.X86_64 (CellVerifierSite SerialResult)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {y : CosetEvals}
variable {test args body : List Event}

structure Post (c : Context) (t s : Cpu) : Prop where
  image : Installed c s
  dest : canonical (s.rip + delta .cells) = true
  branch : Grants c .cells .resultTest s
  start : canonical (c.base + 574#64) = true
  stop : canonical (c.base + 631#64) = true
  loop : BackAllowed c (stack t) .cells
  test : TestAllowed c (stack t) .cells

theorem Visit.gate (h : Visit c l v t p ys s test args body u) (a : Post c t u)
    {ok : Bool} (status : u.regs.get .rax = if ok then 0 else 10) : Return c .cells ok u :=
  ⟨h.answer.1,a.image,status,h.result.live,a.dest,a.branch⟩

theorem Visit.advance (h : Visit c l v t p ys s test args body u) (a : Post c t u)
    (zero : u.regs.get .rax = 0) (checked : Checked l v p (ys ++ [y]) (byteView u.mem)) :
    Passage c .cells u ∧ Here c l v t p (ys ++ [y]) (following .cells u) := by
  have go := (h.gate a (ok := true) zero).passage (by decide) h.state.bind.sp a.start a.loop
  refine ⟨go,?_,?_,checked.frame h.state.table.room (go.frame h.state)⟩
  · rw [List.length_append,List.length_singleton]
    exact go.state h.state
  · rw [List.length_append,List.length_singleton]
    exact go.cursor h.state h.invoke.lt a.stop a.test

theorem Visit.reject (h : Visit c l v t p ys s test args body u) (a : Post c t u)
    (bad : u.regs.get .rax = 10) :
    Return c .cells false u ∧
    (gated .cells u).rip = c.base + BitVec.ofNat 64 (Entrance.Blocks.offset .restore) ∧
    (gated .cells u).regs.get .rax = 10 := by
  have gate := h.gate a (ok := false) bad
  exact ⟨gate,gate.position,(gate_frame .cells u).2.2.trans bad⟩

theorem Visit.decidePair {q : Cpu}
    (h : Visit c l v t p ys s test args body u) (g : Visit c l v w p ys z test args body q)
    (a : Post c t u) (b : Post c w q) :
    (∃ y, Passage c .cells u ∧ Passage c .cells q ∧
      Here c l v t p (ys ++ [y]) (following .cells u) ∧
      Here c l v w p (ys ++ [y]) (following .cells q)) ∨
    (Return c .cells false u ∧ Return c .cells false q ∧ reference v = (10,none)) := by
  have eq := h.answer.2.status.trans g.answer.2.status.symm
  rcases h.outcome with ⟨y,zero,read,left⟩ | ⟨bad,err⟩
  · rcases g.outcome with ⟨y',zero',other,right⟩ | ⟨bad,_⟩
    · have same : y = y' := Except.ok.inj (read.symm.trans other)
      subst y'
      obtain ⟨first,l⟩ := h.advance a zero left
      obtain ⟨second,r⟩ := g.advance b zero' right
      exact .inl ⟨y,first,second,l,r⟩
    · exact False.elim ((by decide : (0 : BitVec 64) ≠ 10) (zero.symm.trans (eq.trans bad)))
  · exact .inr ⟨(h.reject a bad).1,(g.reject b (eq.symm.trans bad)).1,err⟩

#print axioms Visit.gate
#print axioms Visit.advance
#print axioms Visit.reject
#print axioms Visit.decidePair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Cells
