import Proofs.KzgEvaluate.RISCVStore

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (List Access)} {z w p acc₁ acc₂ p₂ : Fr} {ws ps vs ps₂ : List Fr}

def termCost := sumCost + 8 + 5

structure Summand (c : Context) (s t : CPU) (i : Nat) (a w p x : Fr)
    (es : List (List Access)) : Prop where
  path : c.Path s es t
  effect : Term c.req a w p x (view s) (view t)
  after : AtIndex c t (i+1) (destination true i)

theorem term_pair (h : AtIndex c s i (startPC .scale)) (g : AtIndex d t i (startPC .scale))
    (same : Public c d)
    (l : Accumulator c.req z acc₁ (view s) i (w::ws) (p::ps) (x::vs))
    (r : Accumulator d.req z acc₂ (view t) i (w::ws) (p₂::ps₂) (x::vs)) :
    ∃ u v es, Summand c s u i acc₁ w p x es ∧ Summand d t v i acc₂ w p₂ x es ∧
      es.length ≤ termCost := by
  obtain ⟨_,_,e,a,b,m⟩ := sum_pair h g same l.index l r
  obtain ⟨_,_,f,j,k,n⟩ := commit_pair a.after b.after same
  obtain ⟨u,v,e',p,q,o⟩ := tick_pair j.after k.after same l.index
  exact ⟨u,v,(e ++ f) ++ e',
    ⟨(a.path.append j.path).append p.path,
      (a.effect _ j.result).tick h.running.active.ready.layout p.stable,p.after⟩,
    ⟨(b.path.append k.path).append q.path,
      (b.effect _ k.result).tick g.running.active.ready.layout q.stable,q.after⟩,
    by simp only [List.length_append]; exact Nat.add_le_add (Nat.add_le_add m n) o⟩

structure Total (c : Context) (s t : CPU) (a : Fr) (es : List (List Access)) : Prop where
  path : c.Path s es t
  result : residue (view t) c.req.result = FrInverse.encodeValue a
  after : AtIndex c t 4096 (tickOut true)
  point : QuotientInDomain.Holds c.req.point (view s) (view t)
  roots : QuotientInDomain.Holds c.req.roots (view s) (view t)

private theorem heads (l : Accumulator c.req z acc₁ (view s) i (w::ws) ps vs) :
    (∃ p tail, ps = p :: tail) ∧ (∃ v tail, vs = v :: tail) := by
  constructor
  · have h := l.parallel
    cases ps with
    | nil => simp at h
    | cons p tail => exact ⟨_,_,rfl⟩
  · have h := l.count
    cases vs with
    | nil => simp at h
    | cons v tail => exact ⟨_,_,rfl⟩

theorem total_pair (h : AtIndex c s i (startPC .scale)) (g : AtIndex d t i (startPC .scale))
    (same : Public c d)
    (l : Accumulator c.req z acc₁ (view s) i (w::ws) ps vs)
    (r : Accumulator d.req z acc₂ (view t) i (w::ws) ps₂ vs) :
    ∃ u v es, Total c s u (sum acc₁ (w::ws) ps vs) es ∧
      Total d t v (sum acc₂ (w::ws) ps₂ vs) es ∧ es.length ≤ (ws.length+1) * termCost := by
  induction ws generalizing w s t i acc₁ acc₂ ps ps₂ vs with
  | nil =>
    obtain ⟨⟨p,ps,rfl⟩,⟨v,vs,rfl⟩⟩ := heads (c := c) (s := s) l
    obtain ⟨q,qs,rfl⟩ := (heads (c := d) (s := t) r).1
    obtain ⟨u,v,e,a,b,n⟩ := term_pair h g same l r
    have left := l.next h.running.active.ready.layout.valid a.effect
    have right := r.next g.running.active.ready.layout.valid b.effect
    have eq : i+1 = 4096 := l.length
    have last : destination true i = tickOut true := by rw [destination,eq]; rfl
    have pa := a.after
    have pb := b.after
    rw [eq,last] at pa pb
    rw [eq] at left right
    rw [Evaluate.advance,Evaluate.advance]
    exact ⟨u,v,e,⟨a.path,left.done,pa,a.effect.point,a.effect.roots⟩,⟨b.path,right.done,pb,b.effect.point,b.effect.roots⟩,
      by rw [List.length_nil,Nat.zero_add,Nat.one_mul];exact n⟩
  | cons w' ws ih =>
    obtain ⟨⟨p,ps,rfl⟩,⟨v,vs,rfl⟩⟩ := heads (c := c) (s := s) l
    obtain ⟨q,qs,rfl⟩ := (heads (c := d) (s := t) r).1
    obtain ⟨_,_,e,a,b,m⟩ := term_pair h g same l r
    have left := l.next h.running.active.ready.layout.valid a.effect
    have right := r.next g.running.active.ready.layout.valid b.effect
    have cont : destination true i = startPC .scale := by rw [destination,if_pos left.index]; rfl
    have pa := a.after
    have pb := b.after
    rw [cont] at pa pb
    obtain ⟨u,v,f,j,k,n⟩ := ih pa pb left right
    rw [Evaluate.advance,Evaluate.advance]
    refine ⟨u,v,e ++ f,⟨a.path.append j.path,j.result,j.after,a.effect.point.trans j.point,a.effect.roots.trans j.roots⟩,
      ⟨b.path.append k.path,k.result,k.after,b.effect.point.trans k.point,b.effect.roots.trans k.roots⟩,?_⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul (ws.length+1),Nat.add_comm e.length]
    exact Nat.add_le_add n m

end Crypto.Kzg.Evaluate.RISCV64
