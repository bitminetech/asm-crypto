import Proofs.KzgBatchImages.Counts

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Counts
open BatchImages (CountField)

inductive Field where
  | cells | proofs | indices

def Field.key : Field → CountField
  | .cells => .cells
  | .proofs => .cellProofs
  | .indices => .indices

def Field.size (v : Input) : Field → Nat
  | .cells => v.cells.size
  | .proofs => v.proofs.size
  | .indices => v.indices.length

def Matches (v : Input) :=
  v.cells.size = v.commitments.size ∧ v.proofs.size = v.commitments.size ∧
    v.indices.length = v.commitments.size

instance (v : Input) : Decidable (Matches v) := by unfold Matches; infer_instance

abbrev Word := BitVec 64

/-- The machine PC selects the next comparison. A mismatch skips every
remaining header read, even if the last list has a different length too. -/
structure Program (S E D : Type) where
  pc : S → Word
  frame : S → D
  enter : Field → Word
  accept : Word
  reject : Word
  cost : Nat
  step : Field → S → S
  events : Field → S → List E

variable {S E D : Type} (p : Program S E D)

def Program.next (k : Field) : Word :=
  match k with
  | .cells => p.enter .proofs
  | .proofs => p.enter .indices
  | .indices => p.accept

def Program.run (base : Word) (s : S) : S × List E :=
  let t := p.step .cells s
  let a := p.events .cells s
  if p.pc t = base + p.reject then (t,a) else
  let u := p.step .proofs t
  let b := p.events .proofs t
  if p.pc u = base + p.reject then (u,a ++ b) else
  (p.step .indices u,a ++ b ++ p.events .indices u)

structure Rule (base : Word) (v : Input) (valid : D → Prop) : Prop where
  distinct : p.enter .proofs ≠ p.reject ∧ p.enter .indices ≠ p.reject ∧ p.accept ≠ p.reject
  step : ∀ k s, valid (p.frame s) → p.pc s = base + p.enter k →
    p.pc (p.step k s) = base + (if Field.size v k = v.commitments.size then p.next k else p.reject) ∧
    p.frame (p.step k s) = p.frame s ∧ (p.events k s).length = p.cost
  trace : ∀ k s t, valid (p.frame s) → valid (p.frame t) → p.pc s = p.pc t →
    p.events k s = p.events k t

def reads (v : Input) : Nat :=
  if v.cells.size ≠ v.commitments.size then 1 else
  if v.proofs.size ≠ v.commitments.size then 2 else 3

variable {p} {v : Input} {base : Word} {valid : D → Prop} {s t : S}

theorem Rule.paired (h : Rule p base v valid) (ls : valid (p.frame s)) (lt : valid (p.frame t))
    (ps : p.pc s = base + p.enter .cells) (pt : p.pc t = base + p.enter .cells) :
    let a := p.run base s
    let b := p.run base t
    p.pc a.1 = base + (if Matches v then p.accept else p.reject) ∧
    p.frame a.1 = p.frame s ∧ a.2.length = reads v * p.cost ∧ a.2 = b.2 := by
  obtain ⟨pc,fc,nc⟩ := h.step .cells s ls ps
  obtain ⟨qc,gc,_⟩ := h.step .cells t lt pt
  have tc := h.trace .cells s t ls lt (ps.trans pt.symm)
  dsimp only [Program.run]
  simp only [Field.size,Program.next] at pc qc
  by_cases c : v.cells.size = v.commitments.size
  · rw [if_pos c] at pc qc
    have first : base + p.enter .proofs ≠ base + p.reject := by
      simpa using h.distinct.1
    have l : valid (p.frame (p.step .cells s)) := fc.symm ▸ ls
    have r : valid (p.frame (p.step .cells t)) := gc.symm ▸ lt
    obtain ⟨pp,fp,np⟩ := h.step .proofs _ l pc
    obtain ⟨qp,gp,_⟩ := h.step .proofs _ r qc
    have tp := h.trace .proofs _ _ l r (pc.trans qc.symm)
    simp only [Field.size,Program.next] at pp qp
    simp only [pc,qc,if_neg first]
    by_cases pr : v.proofs.size = v.commitments.size
    · rw [if_pos pr] at pp qp
      have second : base + p.enter .indices ≠ base + p.reject := by
        simpa using h.distinct.2.1
      have li : valid (p.frame (p.step .proofs (p.step .cells s))) := fp.symm ▸ l
      have ri : valid (p.frame (p.step .proofs (p.step .cells t))) := gp.symm ▸ r
      obtain ⟨pi,fi,ni⟩ := h.step .indices _ li pp
      have ti := h.trace .indices _ _ li ri (pp.trans qp.symm)
      simp only [pp,qp,if_neg second,pi,fi,fp,fc,List.length_append,nc,np,ni]
      simp [Field.size,Program.next,Matches,c,pr,reads,tc,tp,ti]
      <;> omega
    · simp [pp,qp,pr,fp,fc,Matches,c,reads,nc,np,← tc,← tp] <;> omega
  · simp [pc,qc,c,fc,Matches,reads,nc,← tc]

theorem Rule.rejected (h : Rule p base v valid) (ls : valid (p.frame s))
    (ps : p.pc s = base + p.enter .cells) (space : BatchResult.required v.commitments.size ≤ v.capacity)
    (bad : p.pc (p.run base s).1 = base + p.reject) : reference v = (15,none) := by
  have pc := (h.paired ls ls ps ps).1
  apply mismatch _ space
  apply Classical.byContradiction
  intro all
  simp only [not_or,ne_eq,Decidable.not_not] at all
  rw [if_pos (show Matches v from all),bad] at pc
  exact h.distinct.2.2 (by simpa using pc.symm)

#print axioms Rule.paired
#print axioms Rule.rejected
end Crypto.Kzg.VerifyCellKzgProofBatch.Counts
