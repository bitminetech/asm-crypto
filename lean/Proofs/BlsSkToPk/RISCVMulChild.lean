import Proofs.BlsSkToPk.RISCVMulCode

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (ImageGrants images_public entryLiteral EntryLiteral
  EntryChildCode activeStack doubleAnchor addAnchor double_placement add_placement savedArea)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 4600000


theorem dbl_mem (s : CPU) : (dbl s).mem = s.mem := by cases s; rfl
theorem add_mem (s : CPU) : (add s).mem = s.mem := by cases s; rfl

theorem AtMul.child {s t : CPU} {e} (h : AtMul s t) (p : Replay (imagesAt s) s e t)
    (good : (layoutAt s).Good) (data : MulPools s)
    (l : Loaded (BlsG1Mul.Standard.RISCV64.imagesAt t) t.mem) (g : ImageGrants t t) :
    EntryChildCode t := by
  obtain ⟨pc,sp,d,a⟩ := h.anchors
  have ds : (dbl t).pc = (dbl (anchor s)).pc := congrArg BlsG1Mul.Standard.RISCV64.doubleBase pc
  have as' : (add t).pc = (add (anchor s)).pc := congrArg BlsG1Mul.Standard.RISCV64.addBase pc
  have sv : savedArea t = savedArea (anchor s) := by rw [savedArea,savedArea,sp]
  have placed (u : CPU) (m : u.mem = t.mem) :
      Loaded (BlsG1Mul.Standard.RISCV64.imagesAt t) u.mem ∧ ImageGrants t u := by
    refine ⟨by rw [m];exact l,?_⟩
    exact ⟨fun i => by rw [m];exact g.executable i, g.even⟩
  obtain ⟨l₁,g₁⟩ := placed _ (dbl_mem t)
  obtain ⟨l₂,g₂⟩ := placed _ (add_mem t)
  refine ⟨double_code_preserved s s t (dbl (anchor s)) (dbl t) p ((dbl_mem _).trans (anchor_mem s)) (dbl_mem t) d ds
    (h.outside good) data.doubleAway (double_placement t (dbl t) rfl l₁ g₁) data.child.double,
    add_code_preserved s s t (add (anchor s)) (add t) p ((add_mem _).trans (anchor_mem s)) (add_mem t) a as'
    (h.outside good) data.addAway data.oneAway (add_placement t (add t) rfl l₂ g₂) data.child.add,?_,?_,?_⟩
  · intro op
    change (savedArea t).Disjoint (BlsG1Double.Standard.RISCV64.poolRegion (dbl t) op)
    have eq : BlsG1Double.Standard.RISCV64.poolRegion (dbl t) op =
        BlsG1Double.Standard.RISCV64.poolRegion (dbl (anchor s)) op := by
      cases op <;> simp only [BlsG1Double.Standard.RISCV64.poolRegion,ds]
    rw [sv,eq]
    exact data.child.doubleSavedPool op
  · intro op
    change (savedArea t).Disjoint (BlsG1Add.Standard.RISCV64.poolRegion (add t) op)
    have eq : BlsG1Add.Standard.RISCV64.poolRegion (add t) op =
        BlsG1Add.Standard.RISCV64.poolRegion (add (anchor s)) op := by
      cases op <;> simp only [BlsG1Add.Standard.RISCV64.poolRegion,as']
    rw [sv,eq]
    exact data.child.addSavedPool op
  · change (savedArea t).Disjoint (BlsG1Add.Standard.RISCV64.oneRegion (add t))
    rw [sv,BlsG1Add.Standard.RISCV64.oneRegion,as']
    exact data.child.addSavedOne

end Crypto.BlsSkToPk.RISCV64
