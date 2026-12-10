import Proofs.BlsG1Mul.RISCVStandardAmbientWindows
import Proofs.BlsG1Mul.RISCVStandardSailTransfer

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_read restricted_write)
open Crypto.P256.PointLoad.ARM64 (Readable)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def scopeAt (s : CPU) : BorrowScope where
  shared p := codeBytes s p ∨ (entryLiteral s).Contains p ∨
    (pointRegion (s.reg 10#5)).Contains p ∨ (⟨s.reg 11#5, 32⟩ : Region).Contains p ∨
    (∃ op, (Crypto.BlsG1Double.Standard.RISCV64.poolRegion (doubleAnchor s (prepared s)) op).Contains p) ∨
    (∃ op, (Crypto.BlsG1Add.Standard.RISCV64.poolRegion (addAnchor s (prepared s)) op).Contains p) ∨
    (Crypto.BlsG1Add.Standard.RISCV64.oneRegion (addAnchor s (prepared s))).Contains p
  exclusive p := (pointRegion (s.reg 12#5)).Contains p ∨ (entryStack s).Contains p

theorem clipped_stack (s : CPU) (h : EntryStackRights s) : EntryStackRights (view (scopeAt s) s) := by
  have shape : entryStack (view (scopeAt s) s) = entryStack s := by simp [entryStack, view_register]
  rw [show EntryStackRights (view (scopeAt s) s) ↔
    (entryStack (view (scopeAt s) s)).Valid ∧
    (∀ p, (entryStack (view (scopeAt s) s)).Contains p → (view (scopeAt s) s).mem.canRead p 1 = true) ∧
    (∀ p, (entryStack (view (scopeAt s) s)).Contains p → (view (scopeAt s) s).mem.canWrite p 1 = true) from Iff.intro
      (fun a => ⟨a.valid,a.readable,a.writable⟩) (fun a => ⟨a.1,a.2.1,a.2.2⟩)]
  rw [shape, view_mem]
  refine ⟨h.valid, ?_, ?_⟩
  · intro p hp
    have held : ∀ i < 1, (scopeAt s).protected (p + BitVec.ofNat 64 i) := by
      intro i hi
      have eq : i = 0 := by omega
      subst i
      simpa only [BitVec.add_zero] using (show (scopeAt s).protected p from Or.inr (Or.inr hp))
    rw [restricted_read held]
    exact h.readable p hp
  · intro p hp
    have held : ∀ i < 1, (scopeAt s).exclusive (p + BitVec.ofNat 64 i) := by
      intro i hi
      have eq : i = 0 := by omega
      subst i
      simpa [scopeAt] using (Or.inr hp : (pointRegion (s.reg 12#5)).Contains p ∨ (entryStack s).Contains p)
    rw [restricted_write held]
    exact h.writable p hp

theorem clipped_inputs (s : CPU) (h : EntryInputs s) : EntryInputs (view (scopeAt s) s) := by
  have stack : entryStack (view (scopeAt s) s) = entryStack s := by simp [entryStack, view_register]
  have point : pointRegion ((view (scopeAt s) s).reg 10#5) = pointRegion (s.reg 10#5) := by rw [view_register]
  have scalar : (⟨(view (scopeAt s) s).reg 11#5, 32⟩ : Region) = ⟨s.reg 11#5,32⟩ := by rw [view_register]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [view_mem,point]
    exact clipped_readable _ _ _ h.pointRead (fun p hit => Or.inl (Or.inr (Or.inr (Or.inl hit))))
  · rw [view_mem,scalar]
    exact clipped_readable _ _ _ h.scalarRead (fun p hit => Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hit)))))
  · simpa only [view_register] using h.pointAligned
  · simpa only [view_register] using h.scalarAligned
  · rw [stack,point]; exact h.pointAway
  · rw [stack,scalar]; exact h.scalarAway

#print axioms clipped_stack
#print axioms clipped_inputs
end Crypto.BlsG1Mul.Standard.RISCV64
