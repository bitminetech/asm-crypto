import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateAdvance

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)

structure StoreAccess (c : Context) (s : State) : Prop where
  image : Installed c s
  write : CopyAccess s

def copyLog (s : State) := decodedEvents (code .copy) s
def CopyPath (c : Context) (s : State) (log : Events) :=
  Path c s log (placed s)

theorem copy_count (s : State) : (copyLog s).length = 6 := by
  rfl

attribute [local irreducible] added addEntry total placed
variable (h : AddSite c l v p y es u i j sum coeff s)
include h

theorem AddSite.copy_path (r : StoreAccess c (added c s)) :
    CopyPath c (added c s) (copyLog (added c s)) ∧ Installed c (placed (added c s)) := by
  have live := (h.copy_regs r.write).1.2.2.2.2.2.2.2.2.2.trans h.effect.1.live
  unfold placed copied at live
  have path := replay (c := c) .copy _ h.returned.1 r.image live
  unfold CopyPath copyLog placed copied
  exact ⟨path,Blocks.keep path r.image⟩

theorem AddSite.copy_same (z : AddSite c l v p y es w i j sum coeff t)
    (same : stack u = stack w) (a : CopyAccess (added c s)) (b : CopyAccess (added c t)) :
    copyLog (added c s) = copyLog (added c t) := by
  have sp := h.returned.2.trans ((congrArg Stack.body same).trans z.returned.2.symm)
  have pc := h.returned.1.trans z.returned.1.symm
  exact copy_trace _ _ a b pc sp (h.dest.trans z.dest.symm)

#print axioms copy_count
#print axioms AddSite.copy_path
#print axioms AddSite.copy_same
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
