import Proofs.KzgVerifyCellKzgProofBatch.X86SumResume

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

attribute [local irreducible] args located launch result

open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell allPerm_true_iff codeLoaded_of_cells)
theorem Site.installed (h : Site c l v p y u i s) (sep : Powers.Separated c l v (stack u)) :
    Installed c (result c s) := by
  have start := h.visit.fetch.image
  have cell (j : Nat) (hi : j < byteLength (Calls.bytes c.adx .verify)) :
      (byteView (result c s).mem).cells (c.base + BitVec.ofNat 64 j) =
        (byteView s.mem).cells (c.base + BitVec.ofNat 64 j) := by
    exact h.outside _ (sep j hi).2
  intro j hi
  have eq := read8_of_cell _ (cell j hi)
  rw [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read] at eq
  exact (congrArg UInt8.ofBitVec eq).trans (start j hi)

structure Access (c : Context) (l : Layout) (v : Input) (u s : Cpu) : Prop where
  sep : Powers.Separated c l v (stack u)
  restore : Grants c .restore (result c s)
  grant : VectorCopy.Ready c (restored c s) VectorCopy.moves
  target : canonical (c.base + 1020#64) = true
  rights : Grants c .back (placed c s)

def copyLog (c : Context) (s : Cpu) := Native.eventsFor (code .restore) (result c s) ++
    VectorCopy.trace VectorCopy.moves (restored c s)

def CopyPath (c : Context) (s : Cpu) (log : Log) :=
  ∃ xs ys, log = xs ++ ys ∧ Path c (result c s) xs (restored c s) ∧
    VectorCopy.Walk c (restored c s) ys (placed c s)

theorem Site.writes (h : Site c l v p y u i s) (r : Access c l v u s) :
    CopyPath c s (copyLog c s) ∧ Back c l v p y u i (placed c s) := by
  have image := h.installed r.sep
  have after := h.copy_path image r.grant
  exact ⟨⟨_,_,rfl,h.restore_path image r.restore,after.1⟩,h.back after.2 r.target r.rights⟩

theorem Site.same_log (h : Site c l v p y u i s) (g : Site c l v p y w i t)
    (same : stack u = stack w) :
    copyLog c s = copyLog c t := by
  have sp := h.returned.2.trans ((congrArg Stack.body same).trans g.returned.2.symm)
  have pc := h.returned.1.trans g.returned.1.symm
  obtain ⟨_,_,ip,d,p,live⟩ := h.restored
  obtain ⟨_,_,ip',d',p',live'⟩ := g.restored
  have vec := VectorCopy.same_trace _ _ live live' (ip.trans ip'.symm)
    (p.trans ((congrArg Stack.body same).trans p'.symm)) (d.trans d'.symm)
  rw [copyLog,copyLog,restore_trace _ _ pc sp,vec]

#print axioms Site.installed
#print axioms Site.writes
#print axioms Site.same_log
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
