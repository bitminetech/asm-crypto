import Proofs.BlsG1Mul.RISCVStandardAmbientChildren

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem clipped_child (s : CPU) (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem)
    (grants : ImageGrants s s) (h : EntryChildCode s) :
    EntryChildCode (view (scopeAt s) s) := by
  let v := view (scopeAt s) s
  let od := doubleAnchor s (prepared s)
  let nd := doubleAnchor v (prepared v)
  let oa := addAnchor s (prepared s)
  let na := addAnchor v (prepared v)
  have dm : nd.mem = restrictMem (scopeAt s) od.mem := by
    simp [nd, od, double_anchor_mem, prepared, Crypto.RISCV64.CPU.put, v, view_mem]
  have am : na.mem = restrictMem (scopeAt s) oa.mem := by
    simp [na, oa, add_anchor_mem, prepared, Crypto.RISCV64.CPU.put, v, view_mem]
  have ds : activeStack nd = activeStack od := by
    rw [show activeStack nd = activeStack (prepared v) from double_anchor_stack v (prepared v), show activeStack od = activeStack (prepared s) from double_anchor_stack s (prepared s)]
    simp [activeStack, prepared, Crypto.RISCV64.reg_put, v, view_register]
  have astack : activeStack na = activeStack oa := by
    rw [show activeStack na = activeStack (prepared v) from add_anchor_stack v (prepared v), show activeStack oa = activeStack (prepared s) from add_anchor_stack s (prepared s)]
    simp [activeStack, prepared, Crypto.RISCV64.reg_put, v, view_register]
  have dp : ∀ op, Crypto.BlsG1Double.Standard.RISCV64.poolRegion nd op =
      Crypto.BlsG1Double.Standard.RISCV64.poolRegion od op := by
    intro op
    cases op <;> simp [nd, od, Crypto.BlsG1Double.Standard.RISCV64.poolRegion, doubleAnchor, v, view_pc]
  have ap : ∀ op, Crypto.BlsG1Add.Standard.RISCV64.poolRegion na op =
      Crypto.BlsG1Add.Standard.RISCV64.poolRegion oa op := by
    intro op
    cases op <;> simp [na, oa, Crypto.BlsG1Add.Standard.RISCV64.poolRegion, addAnchor, v, view_pc]
  have ao : Crypto.BlsG1Add.Standard.RISCV64.oneRegion na =
      Crypto.BlsG1Add.Standard.RISCV64.oneRegion oa := by
    simp [na, oa, Crypto.BlsG1Add.Standard.RISCV64.oneRegion, addAnchor, v, view_pc]
  have dc : ∀ r, Crypto.BlsG1Double.Standard.RISCV64.extent nd r =
      Crypto.BlsG1Double.Standard.RISCV64.extent od r := by
    intro r
    cases r <;> simp [nd, od, Crypto.BlsG1Double.Standard.RISCV64.extent,
      Crypto.BlsG1Double.Standard.RISCV64.Image.addr, doubleAnchor, v, view_pc]
  have ac : ∀ r, Crypto.BlsG1Add.Standard.RISCV64.extent na r =
      Crypto.BlsG1Add.Standard.RISCV64.extent oa r := by
    intro r
    cases r <;> simp [na, oa, Crypto.BlsG1Add.Standard.RISCV64.extent,
      Crypto.BlsG1Add.Standard.RISCV64.Image.addr, addAnchor, v, view_pc]
  have ld := clipped_code s loaded
  have gd := clipped_grants s grants
  have ldD : Crypto.RISCV64.Linked.Loaded (imagesAt v) nd.mem := by
    simpa [v, nd, double_anchor_mem, prepared, Crypto.RISCV64.CPU.put] using ld
  have ldA : Crypto.RISCV64.Linked.Loaded (imagesAt v) na.mem := by
    simpa [v, na, add_anchor_mem, prepared, Crypto.RISCV64.CPU.put] using ld
  have gdD : ImageGrants v nd := by
    refine ⟨?_, gd.even⟩
    intro r
    change v.mem.canExec _ _ = true
    exact gd.executable r
  have gdA : ImageGrants v na := by
    refine ⟨?_, gd.even⟩
    intro r
    change v.mem.canExec _ _ = true
    exact gd.executable r
  have pd := double_placement v nd rfl ldD gdD
  have pa := add_placement v na rfl ldA gdA
  have hd : ∀ op p, (Crypto.BlsG1Double.Standard.RISCV64.poolRegion od op).Contains p →
      (scopeAt s).protected p := by
    intro op p hit
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨op,hit⟩)))))
  have ha : ∀ op p, (Crypto.BlsG1Add.Standard.RISCV64.poolRegion oa op).Contains p →
      (scopeAt s).protected p := by
    intro op p hit
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨op,hit⟩))))))
  have ho : ∀ p, (Crypto.BlsG1Add.Standard.RISCV64.oneRegion oa).Contains p →
      (scopeAt s).protected p := by
    intro p hit
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hit))))))
  refine ⟨clipped_double_code _ od nd h.double dm ds dp dc pd hd,
    clipped_add_code _ oa na h.add am astack ap ao ac pa ha ho, ?_, ?_, ?_⟩
  · intro op
    rw [dp]
    simpa [v, savedArea, view_register] using h.doubleSavedPool op
  · intro op
    rw [ap]
    simpa [v, savedArea, view_register] using h.addSavedPool op
  · rw [ao]
    simpa [v, savedArea, view_register] using h.addSavedOne

#print axioms clipped_child
end Crypto.BlsG1Mul.Standard.RISCV64
