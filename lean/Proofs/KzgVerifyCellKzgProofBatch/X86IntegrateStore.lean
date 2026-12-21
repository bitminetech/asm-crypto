import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateAdvance

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)

structure StoreAccess (c : Context) (s : Cpu) : Prop where
  image : Installed c s
  restore : Grants c .restore s
  vector : Sum.VectorCopy.Ready c (restored s) Sum.VectorCopy.moves

def copyLog (s : Cpu) := Native.eventsFor (code .restore) s ++
  Sum.VectorCopy.trace Sum.VectorCopy.moves (restored s)
def CopyPath (c : Context) (s : Cpu) (log : Events) :=
  ∃ xs ys, log = xs ++ ys ∧ Path c s xs (restored s) ∧ Sum.VectorCopy.Walk c (restored s) ys (placed s)

theorem copy_count (s : Cpu) : (copyLog s).length = 5 := by
  rw [copyLog,List.length_append];rfl

attribute [local irreducible] added addEntry total placed
variable (h : AddSite c l v p y es u i j sum coeff s)
include h

theorem AddSite.copy_path (r : StoreAccess c (added c s)) :
    CopyPath c (added c s) (copyLog (added c s)) ∧ Installed c (placed (added c s)) := by
  obtain ⟨front,back,image⟩ := Integrate.copy_path h.returned.1 r.image h.effect.1.live r.restore r.vector
  exact ⟨⟨_,_,rfl,front,back⟩,image⟩

theorem AddSite.copy_same (z : AddSite c l v p y es w i j sum coeff t)
    (same : stack u = stack w) :
    copyLog (added c s) = copyLog (added c t) := by
  have sp := h.returned.2.trans ((congrArg Stack.body same).trans z.returned.2.symm)
  have pc := h.returned.1.trans z.returned.1.symm
  obtain ⟨k,_,ip,_⟩ := restore_effect _ h.effect.1.live
  obtain ⟨k',_,ip',_⟩ := restore_effect _ z.effect.1.live
  have vec := Sum.VectorCopy.same_trace _ _ (k.2.2.2.2.2.2.2.trans h.effect.1.live)
    (k'.2.2.2.2.2.2.2.trans z.effect.1.live) (ip.trans ((congrArg (· + 5#64) pc).trans ip'.symm))
    (k.1.trans (sp.trans k'.1.symm)) (h.dest.trans z.dest.symm)
  rw [copyLog,copyLog,restore_trace _ _ pc sp,vec]

#print axioms copy_count
#print axioms AddSite.copy_path
#print axioms AddSite.copy_same
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
