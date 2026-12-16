import Proofs.KzgQuotientInDomain.RISCVStep

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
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
variable {es : List (List Access)} {z w p acc₁ acc₂ p₂ y₂ : Fr} {ws ps vs ps₂ : List Fr}

structure AtIndex (c : Context) (s : CPU) (i off : Nat) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 off
  indexEq : s.reg 24#5 = BitVec.ofNat 64 i

theorem AtIndex.begin (b : AtIndex c s i (startPC op.site)) (ok : op ≠ .scale) :
    Before c s i op :=
  ⟨b.running,b.pc,⟨b.running.regs,b.indexEq,fun e => (ok e).elim⟩⟩

def factorCost := (7 + fieldCost .sub) + (7 + fieldCost .mul)
def sumCost := ((7 + fieldCost .diff) + (7 + fieldCost .scale)) + (7 + fieldCost .weight) + (7 + fieldCost .add)

structure Factor (c : Context) (s t : CPU) (i : Nat) (z w : Fr) (es : List (List Access)) : Prop where
  path : c.Path s es t
  effect : FactorStep c.req z w (view s) (view t) i
  after : AtIndex c t i (site .mul + 4)

theorem factor_pair (h : AtIndex c s i (startPC .sub)) (g : AtIndex d t i (startPC .sub))
    (same : Public c d) (hi : i < 4096)
    (l : Pending c.req z (view s) i (w::ws)) (r : Pending d.req z (view t) i (w::ws)) :
    ∃ u v es, Factor c s u i z w es ∧ Factor d t v i z w es ∧ es.length ≤ factorCost := by
  have a := h.running.active.ready.layout
  have b := g.running.active.ready.layout
  obtain ⟨_,_,e,p,q,m⟩ := step_pair (op := .sub) (h.begin (by decide)) (g.begin (by decide)) same hi
    (l.subtract _) (r.subtract _)
  obtain ⟨u,v,f,j,k,n⟩ := step_pair (op := .mul) (p.next rfl (by decide)) (q.next rfl (by decide)) same hi
    (l.multiply a p.effect) (r.multiply b q.effect)
  exact ⟨u,v,e ++ f,
    ⟨p.path.append j.path,build_factor a hi p.effect j.effect,⟨j.running,j.pc,j.indexEq⟩⟩,
    ⟨q.path.append k.path,build_factor b hi q.effect k.effect,⟨k.running,k.pc,k.indexEq⟩⟩,
    by rw [List.length_append]; exact Nat.add_le_add m n⟩

structure Sum (c : Context) (s t : CPU) (i : Nat) (y a w p x : Fr) (es : List (List Access)) : Prop where
  path : c.Path s es t
  after : AtIndex c t i (site .add + 4)
  effect : ∀ m, BatchInverse.Stored c.req.dest (view t) m (residue (view t) (acc c.frame).base) →
    Term c.req y a w p x (view s) m

theorem sum_pair (h : AtIndex c s i (startPC .diff)) (g : AtIndex d t i (startPC .diff))
    (same : Public c d) (hi : i < 4096)
    (l : Accumulator c.req z y acc₁ (view s) i (w::ws) (p::ps) (x::vs))
    (r : Accumulator d.req z y₂ acc₂ (view t) i (w::ws) (p₂::ps₂) (x::vs)) :
    ∃ u v es, Sum c s u i y acc₁ w p x es ∧ Sum d t v i y₂ acc₂ w p₂ x es ∧ es.length ≤ sumCost := by
  have a := h.running.active.ready.layout
  have b := g.running.active.ready.layout
  obtain ⟨_,_,e₁,l₁,r₁,n₁⟩ := step_pair (op := .diff) (h.begin (by decide)) (g.begin (by decide)) same hi
    (l.difference _) (r.difference _)
  obtain ⟨_,_,e₂,l₂,r₂,n₂⟩ := step_pair (op := .scale) (l₁.next rfl (fun _ => rfl)) (r₁.next rfl (fun _ => rfl)) same hi
    (l.scale a l₁.effect) (r.scale b r₁.effect)
  obtain ⟨_,_,e₃,l₃,r₃,n₃⟩ := step_pair (op := .weight) (l₂.next rfl (by decide)) (r₂.next rfl (by decide)) same hi
    (l.weight a l₁.effect l₂.effect) (r.weight b r₁.effect r₂.effect)
  obtain ⟨u,v,e₄,l₄,r₄,n₄⟩ := step_pair (op := .add) (l₃.next rfl (by decide)) (r₃.next rfl (by decide)) same hi
    (l.add a l₁.effect l₂.effect l₃.effect) (r.add b r₁.effect r₂.effect r₃.effect)
  exact ⟨u,v,((e₁ ++ e₂) ++ e₃) ++ e₄,
    ⟨((l₁.path.append l₂.path).append l₃.path).append l₄.path,⟨l₄.running,l₄.pc,l₄.indexEq⟩,
      fun _ => build_term a l₁.effect l₂.effect l₃.effect l₄.effect⟩,
    ⟨((r₁.path.append r₂.path).append r₃.path).append r₄.path,⟨r₄.running,r₄.pc,r₄.indexEq⟩,
      fun _ => build_term b r₁.effect r₂.effect r₃.effect r₄.effect⟩,
    by simp only [List.length_append]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add n₁ n₂) n₃) n₄⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
