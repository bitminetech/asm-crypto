import Proofs.KzgRecoverCellsAndKzgProofs.Data
import Proofs.KzgVerifyBlobKzgProofBatch.CallerFrame

set_option autoImplicit false
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Layout
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion)
open VerifyBlobKzgProofBatch.StackSlots (Preserved)

variable {l : Layout} {v : Input} {k : Stack} {m n t : Arm64.Memory}

theorem Valid.header_in (h : l.Valid v) : Within l.header (l.scratch v) := by
  have eq : l.header = regionSlice (l.scratch v) 0 8 := by simp [Layout.header,scratch,regionSlice]
  rw [eq]
  exact regionSlice_inside _ _ _ h.storage (by simpa [scratch] using h.header)

/-- Memory changes from the prologue, including a count spilled by the x86 wrapper. -/
def StackOnly (k : Stack) (m n : Arm64.Memory) :=
  ∀ q, ¬k.full.Contains q → n.cells q = m.cells q

theorem StackOnly.trans (a : StackOnly k m n) (b : StackOnly k n t) :
    StackOnly k m t := fun q miss => (b q miss).trans (a q miss)

theorem StackOnly.of_region {r : Region} (valid : r.Valid) (inside : Within r k.full)
    (kept : Preserved r.base r.bytes m n) : StackOnly k m n :=
  fun p miss => kept.outside valid p (fun hit => miss (inside p hit))

theorem Space.transport (h : l.Space v k) (data : l.Contents v m) (kept : StackOnly k m n) :
    l.Contents v n := by
  refine data.keep h.valid ?_ ?_
  · intro i q hit
    exact kept q (fun loc => h.inputs i q ⟨loc,hit⟩)
  · intro q hit
    exact kept q (fun loc => h.scratch q ⟨loc,h.valid.header_in q hit⟩)

theorem Space.unpublished (h : l.Space v k) (kept : StackOnly k m n) :
    Unchanged m n l.output ∧ Unchanged m n l.out ∧ Unchanged m n (l.scratch v) ∧
    ∀ i, Unchanged m n (l.source i) :=
  ⟨fun q hit => kept q (fun loc => h.cells q ⟨loc,hit⟩),
    fun q hit => kept q (fun loc => h.proofs q ⟨loc,hit⟩),
    fun q hit => kept q (fun loc => h.scratch q ⟨loc,hit⟩),
    fun i q hit => kept q (fun loc => h.inputs i q ⟨loc,hit⟩)⟩

#print axioms StackOnly.of_region
#print axioms Space.transport
#print axioms Space.unpublished
end Crypto.Kzg.RecoverCellsAndKzgProofs.Layout
