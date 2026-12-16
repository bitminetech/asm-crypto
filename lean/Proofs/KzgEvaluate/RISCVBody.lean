import Proofs.KzgEvaluate.RISCVStep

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
variable {es : List (List Access)} {z w p acc₁ acc₂ p₂ y₂ : Fr} {ws ps vs ps₂ : List Fr}

structure AtIndex (c : Context) (s : CPU) (i off : Nat) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 off
  indexEq : s.reg 23#5 = BitVec.ofNat 64 i

theorem AtIndex.begin (b : AtIndex c s i (startPC op.site)) :
    Before c s i op :=
  ⟨b.running,b.pc,⟨b.running.regs,b.indexEq⟩⟩

def factorCost := 7 + fieldCost .sub
def sumCost := (7 + fieldCost .scale) + (7 + fieldCost .weight) + (7 + fieldCost .add)

structure Factor (c : Context) (s t : CPU) (i : Nat) (z w : Fr) (es : List (List Access)) : Prop where
  path : c.Path s es t
  effect : FactorStep c.req z w (view s) (view t) i
  after : AtIndex c t i (site .sub + 4)

theorem factor_pair (h : AtIndex c s i (startPC .sub)) (g : AtIndex d t i (startPC .sub))
    (same : Public c d) (hi : i < 4096)
    (l : Pending c.req z (view s) i (w::ws)) (r : Pending d.req z (view t) i (w::ws)) :
    ∃ u v es, Factor c s u i z w es ∧ Factor d t v i z w es ∧ es.length ≤ factorCost := by
  have a := h.running.active.ready.layout
  have b := g.running.active.ready.layout
  obtain ⟨u,v,e,p,q,m⟩ := step_pair (op := .sub) h.begin g.begin same hi
    (l.subtract _) (r.subtract _)
  exact ⟨u,v,e,
    ⟨p.path,build_factor a hi p.effect,⟨p.running,p.pc,p.indexEq⟩⟩,
    ⟨q.path,build_factor b hi q.effect,⟨q.running,q.pc,q.indexEq⟩⟩,m⟩

structure Sum (c : Context) (s t : CPU) (i : Nat) (a w p x : Fr) (es : List (List Access)) : Prop where
  path : c.Path s es t
  after : AtIndex c t i (site .add + 4)
  effect : ∀ m, BatchInverse.Stored c.req.dest (view t) m (residue (view t) (temp c.frame).base) →
    Term c.req a w p x (view s) m

theorem sum_pair (h : AtIndex c s i (startPC .scale)) (g : AtIndex d t i (startPC .scale))
    (same : Public c d) (hi : i < 4096)
    (l : Accumulator c.req z acc₁ (view s) i (w::ws) (p::ps) (x::vs))
    (r : Accumulator d.req z acc₂ (view t) i (w::ws) (p₂::ps₂) (x::vs)) :
    ∃ u v es, Sum c s u i acc₁ w p x es ∧ Sum d t v i acc₂ w p₂ x es ∧ es.length ≤ sumCost := by
  have a := h.running.active.ready.layout
  have b := g.running.active.ready.layout
  obtain ⟨_,_,e₁,l₁,r₁,n₁⟩ := step_pair (op := .scale) h.begin g.begin same hi
    (l.scale _) (r.scale _)
  obtain ⟨_,_,e₂,l₂,r₂,n₂⟩ := step_pair (op := .weight) (l₁.next rfl) (r₁.next rfl) same hi
    (l.weight a l₁.effect) (r.weight b r₁.effect)
  obtain ⟨u,v,e₃,l₃,r₃,n₃⟩ := step_pair (op := .add) (l₂.next rfl) (r₂.next rfl) same hi
    (l.add a l₁.effect l₂.effect) (r.add b r₁.effect r₂.effect)
  exact ⟨u,v,(e₁ ++ e₂) ++ e₃,
    ⟨(l₁.path.append l₂.path).append l₃.path,⟨l₃.running,l₃.pc,l₃.indexEq⟩,
      fun _ => build_term a l₁.effect l₂.effect l₃.effect⟩,
    ⟨(r₁.path.append r₂.path).append r₃.path,⟨r₃.running,r₃.pc,r₃.indexEq⟩,
      fun _ => build_term b r₁.effect r₂.effect r₃.effect⟩,
    by simp only [List.length_append];exact Nat.add_le_add (Nat.add_le_add n₁ n₂) n₃⟩

end Crypto.Kzg.Evaluate.RISCV64
