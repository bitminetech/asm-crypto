import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Validation

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

/-- A failure identifies the exact first offending element. An empty list
takes the final bound test immediately. -/
inductive Scanned {n : Nat} (ok : Fin n → Prop) : Option (Fin n) → Prop
  | complete (valid : ∀ i, ok i) : Scanned ok none
  | failed (i : Fin n) (prefixOk : ∀ j : Fin n, j.val < i.val → ok j)
      (bad : ¬ ok i) : Scanned ok (some i)

namespace Scanned
variable {n : Nat} {ok : Fin n → Prop}

theorem valid (h : Scanned ok none) : ∀ i, ok i := by
  cases h with | complete allOk => exact allOk

theorem invalid {i : Fin n} (h : Scanned ok (some i)) : ¬ ok i := by
  cases h with | failed _ _ bad => exact bad

theorem unique {i j : Option (Fin n)} (a : Scanned ok i) (b : Scanned ok j) : i = j := by
  cases a with
  | complete allOk =>
    cases b with
    | complete => rfl
    | failed k _ bad => exact False.elim (bad (allOk k))
  | failed k before bad =>
    cases b with
    | complete allOk => exact False.elim (bad (allOk k))
    | failed l earlier fail =>
      rcases Nat.lt_trichotomy k.val l.val with lt|eq|gt
      · exact False.elim (bad (earlier k lt))
      · exact congrArg some (Fin.ext eq)
      · exact False.elim (fail (before l gt))
end Scanned

/-- The left and right schedules may have different initial ticks and
unrelated private stack and scratch bytes. Each pair of iterations produces
one common trace. The terminal test and an early failure both count. -/
structure Scan (S E : Type) (n : Nat) where
  run : Nat → S → List E → S → Prop
  atHead : Nat → S → Prop
  done : Option (Fin n) → S → Prop
  ok : Fin n → Prop
  limit : Nat
  exitCost : Nat

namespace Scan
variable {n : Nat} {S E : Type}

def Next (c : Scan S E n) (i : Fin n) (s : S) : Prop :=
  (c.ok i ∧ c.atHead (i.val + 1) s) ∨ (¬ c.ok i ∧ c.done (some i) s)

structure Rules (c : Scan S E n) : Prop where
  append : ∀ {tick u v w a b}, c.run tick u a v → c.run (tick + a.length) v b w →
    c.run tick u (a ++ b) w
  last : ∀ (ta tb : Nat) {s t}, c.atHead n s → c.atHead n t →
    ∃ u v es, c.run ta s es u ∧ c.run tb t es v ∧
      c.done none u ∧ c.done none v ∧ es.length ≤ c.exitCost
  step : ∀ (i : Fin n) (ta tb : Nat) {s t}, c.atHead i.val s → c.atHead i.val t →
    ∃ u v es, c.run ta s es u ∧ c.run tb t es v ∧
      c.Next i u ∧ c.Next i v ∧ es.length ≤ c.limit

theorem walk {c : Scan S E n} (rules : c.Rules) (k : Nat) (remaining : k ≤ n)
    (before : ∀ i : Fin n, i.val < k → c.ok i)
    (ta tb : Nat) {s t : S} (left : c.atHead k s) (right : c.atHead k t) :
    ∃ u v es result, c.run ta s es u ∧ c.run tb t es v ∧ Scanned c.ok result ∧
      c.done result u ∧ c.done result v ∧ es.length ≤ (n-k) * c.limit + c.exitCost := by
  by_cases finished : k = n
  · subst k
    obtain ⟨u,v,es,a,b,x,y,m⟩ := rules.last ta tb left right
    exact ⟨u,v,es,none,a,b,.complete (fun i => before i i.isLt),x,y,by simpa using m⟩
  let i : Fin n := ⟨k,by omega⟩
  obtain ⟨u,v,es,a,b,x,y,m⟩ := rules.step i ta tb left right
  have bound : (n-k) * c.limit = (n-(k+1)) * c.limit + c.limit := by
    rw [show n-k = n-(k+1)+1 by omega,Nat.succ_mul]
  rcases x with ⟨pass,x⟩|⟨bad,x⟩
  · have next : c.atHead (k+1) v := (y.resolve_right (fun f => f.1 pass)).2
    have good : ∀ j : Fin n, j.val < k+1 → c.ok j := by
      intro j hj
      by_cases eq : j.val = k
      · rw [show j = i from Fin.ext eq]
        exact pass
      exact before j (by omega)
    obtain ⟨p,r,fs,result,l,h,scan,d,e,cost⟩ :=
      walk rules (k+1) (by omega) good (ta+es.length) (tb+es.length) x next
    refine ⟨p,r,es++fs,result,rules.append a l,rules.append b h,scan,d,e,?_⟩
    rw [List.length_append,bound]
    omega
  · exact ⟨u,v,es,some i,a,b,.failed i before bad,x,
      (y.resolve_left (fun f => bad f.1)).2,by rw [bound]; omega⟩
termination_by n-k
decreasing_by omega

theorem pair {c : Scan S E n} (rules : c.Rules) (ta tb : Nat)
    {s t : S} (left : c.atHead 0 s) (right : c.atHead 0 t) :
    ∃ u v es result, c.run ta s es u ∧ c.run tb t es v ∧ Scanned c.ok result ∧
      c.done result u ∧ c.done result v ∧ es.length ≤ n * c.limit + c.exitCost :=
  walk rules 0 (Nat.zero_le _) (by simp) ta tb left right

#print axioms pair
end Scan
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
