import Proofs.KzgTrustedSetupOfBytes.Series

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Series

/-- The states in a walk are pairs of machine states. The two executions
    use a single trace and may have different private memory. -/
structure Walk (S E : Type) where
  run : S → List E → S → Prop
  append : ∀ {s t u a b}, run s a t → run t b u → run s (a ++ b) u

variable {S E : Type} {w : Walk S E} {s : S} {a b : Nat} {p q : S → Prop}

def Walk.Reach (w : Walk S E) (s : S) (limit : Nat) (post : S → Prop) :=
  ∃ e t, e.length ≤ limit ∧ w.run s e t ∧ post t

theorem Walk.Reach.weaken (h : w.Reach s a p) (bound : a ≤ b)
    (f : ∀ t, p t → q t) : w.Reach s b q := by
  obtain ⟨e,t,len,run,done⟩ := h
  exact ⟨e,t,len.trans bound,run,f t done⟩

theorem Walk.Reach.then_do (h : w.Reach s a p) (f : ∀ t, p t → w.Reach t b q) :
    w.Reach s (a+b) q := by
  obtain ⟨e,t,len,run,done⟩ := h
  obtain ⟨d,u,size,path,last⟩ := f t done
  exact ⟨e ++ d,u,by rw [List.length_append];exact Nat.add_le_add len size,w.append run path,last⟩

theorem Walk.Reach.resume {exit : S → Prop} (h : w.Reach s a (fun t => exit t ∨ p t))
    (f : ∀ t, p t → w.Reach t b (fun u => exit u ∨ q u)) :
    w.Reach s (a+b) (fun t => exit t ∨ q t) := by
  obtain ⟨e,t,len,run,stop | next⟩ := h
  · exact ⟨e,t,by omega,run,.inl stop⟩
  obtain ⟨d,u,size,path,last⟩ := f t next
  exact ⟨e ++ d,u,by rw [List.length_append];exact Nat.add_le_add len size,w.append run path,last⟩

/-- Each iteration either rejects the input or establishes the next prefix.
    The terminal invariant describes the fall-through PC of the last iteration. -/
theorem Walk.series (w : Walk S E) (c : Series) (limit : Nat)
    (atIndex : Nat → S → Prop) (reject : S → Prop)
    (step : ∀ i : Fin c.count, ∀ u, atIndex i.val u →
      w.Reach u limit (fun t => reject t ∨ atIndex (i.val+1) t))
    (s : S) (initial : atIndex 0 s) :
    w.Reach s (c.count*limit) (fun t => reject t ∨ atIndex c.count t) := by
  have walk (n : Nat) (pos : 0 < n) (fit : n ≤ c.count) :
      w.Reach s (n*limit) (fun t => reject t ∨ atIndex n t) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases z : n = 0
      · subst n
        rw [Nat.one_mul]
        exact step ⟨0,fit⟩ s initial
      rw [Nat.succ_mul]
      exact (ih (by omega) (by omega)).resume (step ⟨n,fit⟩)
  exact walk _ c.length_bound.1 le_rfl

/-- All three arrays execute in order. No call is made after rejection. -/
theorem Walk.arrays (w : Walk S E) (setupLimit limit : Nat)
    (ready : Series → S → Prop) (atIndex : Series → Nat → S → Prop)
    (reject accept : S → Prop)
    (prepare : ∀ c u, ready c u → w.Reach u setupLimit (atIndex c 0))
    (step : ∀ c, ∀ i : Fin c.count, ∀ u, atIndex c i.val u →
      w.Reach u limit (fun t => reject t ∨ atIndex c (i.val+1) t))
    (first : ∀ u, atIndex .lagrange 4096 u → ready .monomial u)
    (second : ∀ u, atIndex .monomial 4096 u → ready .second u)
    (finish : ∀ u, atIndex .second 65 u → accept u)
    (s : S) (initial : ready .lagrange s) :
    w.Reach s (3*setupLimit + 8257*limit) (fun t => reject t ∨ accept t) := by
  have run (c : Series) (u : S) (h : ready c u) :
      w.Reach u (setupLimit + c.count*limit) (fun t => reject t ∨ atIndex c c.count t) :=
    (prepare c u h).then_do (w.series c limit (atIndex c) reject (step c))
  have x := run .lagrange s initial
  have y := x.resume (fun t a => run .monomial t (first t a))
  have z := y.resume (fun t a => run .second t (second t a))
  apply z.weaken
  · simp only [Series.count]
    omega
  · intro u h
    exact h.imp_right (finish u)

#print axioms Walk.Reach.weaken
#print axioms Walk.Reach.then_do
#print axioms Walk.Reach.resume
#print axioms Walk.series
#print axioms Walk.arrays

end Crypto.Kzg.TrustedSetupOfBytes
