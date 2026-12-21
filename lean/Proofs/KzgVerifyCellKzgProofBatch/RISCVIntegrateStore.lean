import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateAdvance

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)

structure StoreAccess (c : Context) (s : CPU) : Prop where
  image : Installed c s
  write : Grants c .copy s

def copyLog (s : CPU) := observations (code .copy) s
def CopyPath (c : Context) (s : CPU) (log : Events) :=
  Path c s log (placed s)

theorem copy_count (s : CPU) : (copyLog s).length = 11 := by
  rfl

attribute [local irreducible] added addEntry total placed
variable (h : AddSite c l v p y es u i j sum coeff s)
include h

theorem AddSite.copy_path (r : StoreAccess c (added c s)) :
    CopyPath c (added c s) (copyLog (added c s)) ∧ Installed c (placed (added c s)) := by
  have path := replay (c := c) .copy _ h.returned.1 r.image r.write
  unfold CopyPath copyLog placed copied
  exact ⟨path,Blocks.keep path r.image⟩

theorem AddSite.copy_same (z : AddSite c l v p y es w i j sum coeff t)
    (same : stack u = stack w) :
    copyLog (added c s) = copyLog (added c t) := by
  have sp := h.returned.2.trans ((congrArg Stack.body same).trans z.returned.2.symm)
  have pc := h.returned.1.trans z.returned.1.symm
  exact copy_trace _ _ pc sp (h.saved.2.2.1.trans z.saved.2.2.1.symm) (h.saved.2.2.2.trans z.saved.2.2.2.symm)

#print axioms copy_count
#print axioms AddSite.copy_path
#print axioms AddSite.copy_same
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
