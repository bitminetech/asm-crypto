import Proofs.KzgVerifyCellKzgProofBatch.RowPrefix

set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch

/-- Each row has a wrapper trace before and after its child call. -/
structure RowTrace (α β : Type) where
  test : List α
  args : List α
  body : List β
  tail : List α

def RowTrace.length {α β : Type} (r : RowTrace α β) :=
  r.test.length + r.args.length + r.body.length + r.tail.length

structure ValidationLog (α β : Type) where
  rows : List (RowTrace α β)
  exitTest : List α

def ValidationLog.length {α β : Type} (log : ValidationLog α β) :=
  (log.rows.map RowTrace.length).sum + log.exitTest.length

/-- The two machines can have different initial registers and memory outside the public inputs. -/
structure ValidationLoop (σ α β γ : Type) where
  here : List γ → σ → Prop
  step : List γ → σ → RowTrace α β → Option γ → σ → Prop
  exitPath : σ → List α → σ → Prop

namespace ValidationLoop

variable {σ α β γ : Type} {a b : ValidationLoop σ α β γ}
  {s t u w first other : σ} {ys : List γ} {rs : List (RowTrace α β)} {n budget : Nat}

inductive Reach (a : ValidationLoop σ α β γ) (first : σ) :
    List (RowTrace α β) → List γ → σ → Prop where
  | start (h : a.here [] first) : Reach a first [] [] first
  | append {rs ys s r y u} (prev : Reach a first rs ys s)
      (run : a.step ys s r (some y) u) (atNext : a.here (ys ++ [y]) u) :
      Reach a first (rs ++ [r]) (ys ++ [y]) u

theorem Reach.here (h : Reach a first rs ys s) : a.here ys s := by
  cases h with
  | start init => exact init
  | append _ _ next => exact next

theorem Reach.count (h : Reach a first rs ys s) : rs.length = ys.length := by
  induction h with
  | start => rfl
  | append _ _ _ ih => simp only [List.length_append,List.length_singleton,ih]

inductive Run (a : ValidationLoop σ α β γ) (n : Nat) (first : σ) :
    ValidationLog α β → Option (List γ) → σ → Prop where
  | complete {rs ys s log u} (prev : Reach a first rs ys s)
      (done : ys.length = n) (exitPath : a.exitPath s log u) :
      Run a n first ⟨rs,log⟩ (some ys) u
  | error {rs ys s r u} (prev : Reach a first rs ys s)
      (run : a.step ys s r none u) : Run a n first ⟨rs ++ [r],[]⟩ none u

structure Pair (a b : ValidationLoop σ α β γ) (first other : σ) (n budget : Nat) : Prop where
  advance : ∀ {rs ys s t}, Reach a first rs ys s → Reach b other rs ys t → ys.length < n →
    ∃ r code u w, RowTrace.length r ≤ budget ∧ a.step ys s r code u ∧ b.step ys t r code w ∧
      ∀ y, code = some y → a.here (ys ++ [y]) u ∧ b.here (ys ++ [y]) w
  exit : ∀ {rs ys s t}, Reach a first rs ys s → Reach b other rs ys t → ¬ys.length < n →
    ∃ log u w, List.length log ≤ 3 ∧ ys.length = n ∧ a.exitPath s log u ∧ b.exitPath t log w

private theorem Pair.finish (h : Pair a b first other n budget) (fuel : Nat)
    (left : Reach a first rs ys s) (right : Reach b other rs ys t)
    (enough : n ≤ ys.length + fuel) :
    ∃ log code u w, ValidationLog.length log ≤ (rs.map RowTrace.length).sum + fuel * budget + 3 ∧
      Run a n first log code u ∧ Run b n other log code w := by
  induction fuel generalizing rs ys s t with
  | zero =>
    obtain ⟨log,u,w,len,done,l,r⟩ := h.exit left right (by omega)
    refine ⟨⟨rs,log⟩,some ys,u,w,?_,.complete left done l,.complete right done r⟩
    simp only [ValidationLog.length,Nat.zero_mul]
    omega
  | succ fuel ih =>
    by_cases inside : ys.length < n
    · obtain ⟨r,code,u,w,len,l,g,more⟩ := h.advance left right inside
      rw [Nat.succ_mul]
      cases code with
      | none =>
        refine ⟨⟨rs ++ [r],[]⟩,none,u,w,?_,.error left l,.error right g⟩
        simp only [ValidationLog.length,List.map_append,List.sum_append,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,List.length_nil]
        omega
      | some y =>
        obtain ⟨lu,rw⟩ := more y rfl
        have limit : n ≤ (ys ++ [y]).length + fuel := by
          rw [List.length_append,List.length_singleton]
          omega
        obtain ⟨log,signal,out,last,bound,one,two⟩ := ih (left.append l lu) (right.append g rw) limit
        simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bound
        exact ⟨log,signal,out,last,by omega,one,two⟩
    · obtain ⟨log,u,w,len,done,l,r⟩ := h.exit left right inside
      refine ⟨⟨rs,log⟩,some ys,u,w,?_,.complete left done l,.complete right done r⟩
      simp only [ValidationLog.length]
      omega

theorem Pair.paired (h : Pair a b first other n budget)
    (left : a.here [] first) (right : b.here [] other) :
    ∃ log code u w, ValidationLog.length log ≤ n * budget + 3 ∧
      Run a n first log code u ∧ Run b n other log code w := by
  obtain ⟨log,code,u,w,len,l,r⟩ := h.finish n (.start left) (.start right) (Nat.le_add_left _ _)
  exact ⟨log,code,u,w,by simpa using len,l,r⟩

#print axioms Reach.count
#print axioms Pair.paired
end ValidationLoop
end Crypto.Kzg.VerifyCellKzgProofBatch
