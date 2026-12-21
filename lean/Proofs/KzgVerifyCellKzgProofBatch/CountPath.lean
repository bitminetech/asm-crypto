import Proofs.KzgVerifyCellKzgProofBatch.Counts

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Counts

variable {S E D : Type} {p : Program S E D} {v : Input} {base : Word} {valid : D → Prop}

/-- Lift the comparisons to the machine's execution relation. Each fetch uses
the PC reached by the preceding branch. No fetch follows a failed comparison. -/
theorem Rule.replay (h : Rule p base v valid) (path : S → List E → S → Prop)
    (append : ∀ {a b c xs ys}, path a xs b → path b ys c → path a (xs ++ ys) c)
    (s : S) (initial : valid (p.frame s)) (pc : p.pc s = base + p.enter .cells)
    (step : ∀ k t, p.frame t = p.frame s → p.pc t = base + p.enter k →
      path t (p.events k t) (p.step k t)) :
    path s (p.run base s).2 (p.run base s).1 := by
  have first := step .cells s rfl pc
  obtain ⟨next,fr,_⟩ := h.step .cells s initial pc
  dsimp only [Program.run]
  split
  · exact first
  rename_i miss
  let t := p.step .cells s
  have pos : p.pc t = base + p.enter .proofs := by
    split at next
    · exact next
    · exact (miss next).elim
  have second := append first (step .proofs t fr pos)
  obtain ⟨last,kept,_⟩ := h.step .proofs t (fr.symm ▸ initial) pos
  split
  · exact second
  rename_i miss'
  have addr : p.pc (p.step .proofs t) = base + p.enter .indices := by
    split at last
    · exact last
    · exact (miss' last).elim
  exact append second (step .indices _ (kept.trans fr) addr)

#print axioms Rule.replay
end Crypto.Kzg.VerifyCellKzgProofBatch.Counts
