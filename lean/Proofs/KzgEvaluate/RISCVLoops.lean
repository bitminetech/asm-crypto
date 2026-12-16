import Proofs.KzgEvaluate.RISCVResume

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Kzg.QuotientInDomain (Generated Holds Stream values domain domain_length)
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
variable {z : Fr} {ws ps qs vs : List Fr} {es fs : List (List Access)} {w : CPU}

theorem all_factors (h : AtIndex c s 0 (startPC .sub)) (g : AtIndex d t 0 (startPC .sub))
    (same : Public c d) (len : ws.length = 4096)
    (l : Pending c.req z (view s) 0 ws) (r : Pending d.req z (view t) 0 ws) :
    ∃ u v es, Factors c s u 0 z ws es ∧ Factors d t v 0 z ws es ∧
      es.length ≤ 4096 * (factorCost + 5) := by
  cases ws with
  | nil => simp at len
  | cons a ws =>
    rw [List.length_cons] at len
    rw [← len]
    exact fill_pair h g same l r

theorem all_terms (h : AtIndex c s 0 (startPC .scale)) (g : AtIndex d t 0 (startPC .scale))
    (same : Public c d) (len : ws.length = 4096)
    (l : Accumulator c.req z Fr.zero (view s) 0 ws ps vs)
    (r : Accumulator d.req z Fr.zero (view t) 0 ws qs vs) :
    ∃ u v es, Total c s u (sum Fr.zero ws ps vs) es ∧
      Total d t v (sum Fr.zero ws qs vs) es ∧ es.length ≤ 4096 * termCost := by
  cases ws with
  | nil => simp at len
  | cons a ws =>
    rw [List.length_cons] at len
    rw [← len]
    exact total_pair h g same l r

structure Seed (c : Context) (s : CPU) : Prop where
  atStart : AtIndex c s 0 (startPC .sub)
  shared : ∀ q, c.req.shared q → (view s).cells q = (view c.entry).cells q
  roots : Generated c.req.roots (view s)
  valid : c.req.Canonical (view c.entry)

abbrev Context.point (c : Context) := c.req.atZ (view c.entry)
abbrev Context.polynomial (c : Context) := c.req.polynomial (view c.entry)

theorem Seed.pending (h : Seed c s) : Pending c.req c.point (view s) 0 domain := by
  have l := h.atStart.running.active.ready.layout
  refine ⟨by rw [Nat.zero_add,domain_length],?_,?_⟩
  · have eq : Holds c.req.point (view c.entry) (view s) := fun q hq => h.shared q (.inl hq)
    exact (eq.residue_eq l.valid.z rfl).trans h.valid.point_eq.symm
  · unfold QuotientInDomain.Stream
    rw [domain_length]
    exact values h.roots

theorem Seed.ready (h : Seed c s)
    (inverted : Inverted c w t c.point domain (view s) es)
    (cleared : ResetRun c t u fs) :
    Generated c.req.roots (view u) ∧ Accumulator c.req c.point Fr.zero (view u) 0 domain c.polynomial (inverses c.point domain) := by
  obtain ⟨m,f,out,keep⟩ := inverted.effect
  exact Reset.ready h.atStart.running.active.ready.layout h.valid h.shared h.roots f out keep cleared.clear

def loopsCost (c : Context) :=
  4096 * (factorCost + 5) + batchCost c + 6 + 4096 * termCost

abbrev Context.weighted (c : Context) :=
  sum Fr.zero domain c.polynomial (inverses c.point domain)

structure Computed (c : Context) (s t : CPU) (es : List (List Access)) : Prop where
  path : c.Path s es t
  result : residue (view t) c.req.result = FrInverse.encodeValue c.weighted
  point : residue (view t) c.req.z = FrInverse.encodeValue c.point
  roots : Generated c.req.roots (view t)
  after : AtIndex c t 4096 (tickOut true)

theorem loops (h : Seed c s) (g : Seed d t) (same : Public c d) (point : c.point = d.point) :
    ∃ u v es, Computed c s u es ∧ Computed d t v es ∧ es.length ≤ loopsCost c := by
  have right := g.pending
  rw [← point] at right
  obtain ⟨_,_,e₁,l₁,r₁,n₁⟩ := all_factors h.atStart g.atStart same domain_length h.pending right
  obtain ⟨_,_,e₂,l₂,r₂,n₂⟩ := invert_pair l₁.after r₁.after same domain_length l₁.effect r₁.effect
  obtain ⟨_,_,e₃,l₃,r₃,n₃⟩ := reset_pair l₂.running r₂.running same l₂.pc r₂.pc
  have a := h.ready l₂ l₃
  rw [point] at r₂
  have b := g.ready r₂ r₃
  rw [← point] at b
  obtain ⟨u,v,e₄,l₄,r₄,n₄⟩ := all_terms l₃.after r₃.after same domain_length a.2 b.2
  refine ⟨u,v,((e₁ ++ e₂) ++ e₃) ++ e₄,
    ⟨((l₁.path.append l₂.path).append l₃.path).append l₄.path,
      l₄.result,(l₄.point.residue_eq h.atStart.running.active.ready.layout.valid.z rfl).trans a.2.point,
      Generated.keep (r := c.req) a.1 h.atStart.running.active.ready.layout.valid l₄.roots,l₄.after⟩,
    ⟨((r₁.path.append r₂.path).append r₃.path).append r₄.path,?_,?_,
      Generated.keep (r := d.req) b.1 g.atStart.running.active.ready.layout.valid r₄.roots,r₄.after⟩,?_⟩
  · have eq := r₄.result
    rw [point] at eq
    exact eq
  · rw [← point]
    exact (r₄.point.residue_eq g.atStart.running.active.ready.layout.valid.z rfl).trans b.2.point
  · simp only [List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add n₁ n₂) n₃) n₄

end Crypto.Kzg.Evaluate.RISCV64
