import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumResume

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

attribute [local irreducible] args located launch result

open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff codeLoaded_of_cells)
theorem Site.installed (h : Site c l v p y u i s) (sep : Powers.Separated c l v (stack u)) :
    Installed c (result c s) := by
  have start := h.visit.fetch.image
  have cell (j : Nat) (hi : j < byteLength (Calls.bytes .verify)) :
      (result c s).mem.cells (c.base + BitVec.ofNat 64 j) =
        s.mem.cells (c.base + BitVec.ofNat 64 j) := by
    exact h.outside _ (sep j hi).2
  have perm (i : Nat) (hi : i < byteLength (Calls.bytes .verify)) :
      (result c s).mem.perm (c.base + BitVec.ofNat 64 i) =
        s.mem.perm (c.base + BitVec.ofNat 64 i) := by
    unfold Arm64.Memory.perm
    rw [cell i hi]
  refine ⟨⟨?_,?_⟩,start.2.align,(allPerm_true_iff _ _ _ _).mpr ?_⟩
  · intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cell i hi))).trans (start.1.bytes i hi)
  · intro i hi
    simpa only [perm i hi] using start.1.readOnly i hi
  · intro i hi
    rw [perm i hi]
    exact (allPerm_true_iff _ _ _ _).mp start.2.executable i hi

structure Access (c : Context) (l : Layout) (v : Input) (u s : CPU) : Prop where
  sep : Powers.Separated c l v (stack u)
  grant : Grants c .copy (result c s)

def copyLog (c : Context) (s : CPU) := observations (code .copy) (result c s)

def CopyPath (c : Context) (s : CPU) (log : Log) := Path c (result c s) log (placed c s)

theorem Site.writes (h : Site c l v p y u i s) (r : Access c l v u s) :
    CopyPath c s (copyLog c s) ∧ Back c l v p y u i (placed c s) := by
  have image := h.installed r.sep
  have path : Path c (result c s) (copyLog c s) (placed c s) := by
    unfold placed copied
    exact replay (c := c) .copy _ h.returned.1 image
      r.grant
  exact ⟨path,h.back (Blocks.keep path image)⟩

theorem Site.same_log (h : Site c l v p y u i s) (g : Site c l v p y w i t)
    (same : stack u = stack w) :
    copyLog c s = copyLog c t := by
  have sp := h.returned.2.trans ((congrArg Stack.body same).trans g.returned.2.symm)
  have pc := h.returned.1.trans g.returned.1.symm
  exact copy_trace _ _ pc sp (h.saved.2.2.trans g.saved.2.2.symm)

#print axioms Site.installed
#print axioms Site.writes
#print axioms Site.same_log
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
