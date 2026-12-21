import Proofs.KzgRecoverCellsAndKzgProofs.OrderSteps

set_option autoImplicit false
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

/-- A pair of runs starting at the loop guard. Each step tests the length,
compares one adjacent pair when present, and either exits or advances. -/
structure Loop (S E : Type) (v : Input) where
  path : S → List E → S → Prop
  head : Nat → S → S → Prop
  stop : Bool → S → S → Prop
  append : ∀ {s t u xs ys}, path s xs t → path t ys u → path s (xs ++ ys) u
  step : ∀ {i s t}, head i s t → i < v.indices.length →
    ∃ a b log, path s log a ∧ path t log b ∧ log.length ≤ 9 ∧
      (stop (remaining v i) a b ∨
        (i+1 < v.indices.length ∧ remaining v i = remaining v (i+1) ∧ head (i+1) a b))

theorem Loop.walk {S E v} (m : Loop S E v) {i : Nat} {s t : S}
    (h : m.head i s t) (more : i < v.indices.length) :
    ∃ a b log, m.path s log a ∧ m.path t log b ∧ log.length ≤ 9 * (v.indices.length - i) ∧
      m.stop (remaining v i) a b := by
  obtain ⟨a,b,xs,left,right,len,out⟩ := m.step h more
  rcases out with done | ⟨has,eq,next⟩
  · exact ⟨a,b,xs,left,right,by omega,done⟩
  obtain ⟨u,w,ys,p,q,n,last⟩ := m.walk next has
  rw [eq]
  exact ⟨_,_,_,m.append left p,m.append right q,by rw [List.length_append]; omega,last⟩
termination_by v.indices.length - i

#print axioms Loop.walk
end Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending
