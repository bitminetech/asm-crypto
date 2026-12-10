import Proofs.BlsG1Mul.RISCVStandardAmbientScope

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_read8 restricted_exec)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem clipped_literal (s : CPU) (h : EntryLiteral s) : EntryLiteral (view (scopeAt s) s) := by
  have lit : entryLiteral (view (scopeAt s) s) = entryLiteral s := by simp [entryLiteral, view_pc]
  have stack : entryStack (view (scopeAt s) s) = entryStack s := by simp [entryStack, view_register]
  refine ⟨?_,?_,?_,?_⟩
  · rw [view_mem,lit]
    exact clipped_readable _ _ _ h.readable (fun p hit => Or.inl (Or.inr (Or.inl hit)))
  · rw [lit]; exact h.aligned
  · rw [stack,lit]; exact h.apart
  · rw [view_mem,lit]
    intro i
    change (Crypto.BlsFp6Mul.RISCV64.restrictMem (scopeAt s) s.mem).read8 _ = _
    rw [restricted_read8]
    exact h.loaded i

theorem clipped_grants (s : CPU) (h : ImageGrants s s) :
    ImageGrants (view (scopeAt s) s) (view (scopeAt s) s) := by
  have pc : (view (scopeAt s) s).pc = s.pc := view_pc _ _
  have images := images_public (view (scopeAt s) s) s pc
  refine ⟨?_,?_⟩
  · intro r
    rw [images,view_mem]
    have held : ∀ i < byteLength ((imagesAt s).bytes r) + 2,
        (scopeAt s).protected ((imagesAt s).address r + BitVec.ofNat 64 i) := by
      intro i hi
      exact Or.inl (Or.inl ⟨r,i,hi,rfl⟩)
    rw [restricted_exec held]
    exact h.executable r
  · intro r
    rw [images]
    exact h.even r

theorem clipped_code (s : CPU)
    (h : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem) :
    Crypto.RISCV64.Linked.Loaded (imagesAt (view (scopeAt s) s)) (view (scopeAt s) s).mem := by
  rw [images_public (view (scopeAt s) s) s (view_pc _ _),view_mem]
  exact clipped_loaded _ _ _ h

#print axioms clipped_literal
#print axioms clipped_grants
#print axioms clipped_code
end Crypto.BlsG1Mul.Standard.RISCV64
