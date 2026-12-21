import Proofs.KzgRecoverCellsAndKzgProofs.ShortCopy

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Short
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (slot residue scalar_same load_same)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.Fft (cells)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (CosetEvals)
open Table (Room)
open Arena (area Area Impact usable)
open Pipeline (absent)
open Factor (coeff)

variable {l : Layout} {v : Input} {k : Stack} {a b : Area} {i j : Nat}
  {m n t : Arm64.Memory} {ys : List CosetEvals} {p : Array Fr} {x : Fr}

open Arena (Roots Reduced VectorAt permuted preservePrefix)
open EthLib.Cryptography.Kzg (cellToCosetEvals)
open Gap (Stores)
variable {u : Arm64.Memory}

structure Data (l : Layout) (v : Input) (k : Stack) (u : Arm64.Memory)
    (ys : List CosetEvals) (m : Arm64.Memory) : Prop where
  table : Table.State l v k u m
  parsed : v.cells.mapM cellToCosetEvals = .ok ys.toArray
  roots : Roots l v m

theorem Data.canonical (d : Data l v k u ys m) : Canonical v := by
  intro i
  by_contra err
  obtain ⟨e,fail⟩ := ComputeVerifyCellKzgProofBatchChallenge.cells_rejected v.cells i err
  exact absurd (d.parsed.symm.trans fail) (by intro h; cases h)

theorem Data.keep (d : Data l v k u ys m) (table : Table.State l v k u n)
    (same : Unchanged m n (area l v .roots)) : Data l v k u ys n :=
  ⟨table,d.parsed,preservePrefix (usable table.room.space.valid table.room.ready .roots).valid
    rfl d.roots same⟩

theorem Data.change (d : Data l v k u ys m) (f : Impact l v k a m n) (ne : a ≠ .roots) :
    Data l v k u ys n := d.keep (f.update d.table) (f.other d.table.room ne)

structure Domain (l : Layout) (v : Input) (k : Stack) (u : Arm64.Memory)
    (ys : List CosetEvals) (m : Arm64.Memory) : Prop extends Data l v k u ys m where
  values : VectorAt l v .extended m (permuted v ys.toArray)
  reduced : Reduced l v m
  gaps : Stores l v (absent v) m

def Stable (l : Layout) (v : Input) (m n : Arm64.Memory) :=
  ∀ a, a ≠ .short → a ≠ .factor → a ≠ .temporary → a ≠ .rvTemporary → Unchanged m n (area l v a)

theorem Domain.keep (d : Domain l v k u ys m) (table : Table.State l v k u n)
    (same : Stable l v m n) : Domain l v k u ys n := by
  have r := d.table.room
  have miss := same .missing (by decide) (by decide) (by decide) (by decide)
  refine ⟨d.toData.keep table (same .roots (by decide) (by decide) (by decide) (by decide)),
    d.values.keep r rfl (same .extended (by decide) (by decide) (by decide) (by decide)),
    preservePrefix (usable r.space.valid r.ready .reduced).valid rfl d.reduced
      (same .reduced (by decide) (by decide) (by decide) (by decide)),?_⟩
  intro i hi
  have lim := absent_size r.ready
  have fit : 8 * i + 8 ≤ (area l v .missing).bytes := by change _ ≤ 1024;omega
  exact (load_same _ (usable r.space.valid r.ready .missing).valid _ fit miss).trans (d.gaps i hi)

theorem Domain.change (d : Domain l v k u ys m) (f : Impact l v k a m n)
    (ok : a = .short ∨ a = .factor) : Domain l v k u ys n := by
  apply d.keep (f.update d.table)
  intro b h j _ _
  apply f.other d.table.room
  rcases ok with rfl|rfl
  · exact Ne.symm h
  · exact Ne.symm j

theorem Domain.stack (d : Domain l v k u ys m) (f : Layout.StackOnly k m n) :
    Domain l v k u ys n :=
  d.keep (d.table.stack f) fun a _ _ _ _ q hit =>
    f q (fun z => d.table.room.space.scratch q
      ⟨z,(usable d.table.room.space.valid d.table.room.ready a).inside q hit⟩)

def amount (l : Layout) (v : Input) := (area l v .missing).base + 1016#64

theorem amountKeep (r : Room l v k) (h : Stable l v m n) :
    n.read64 (amount l v) = m.read64 (amount l v) :=
  load_same _ (usable r.space.valid r.ready .missing).valid 1016 (by change _ ≤ 1024;decide)
    (h .missing (by decide) (by decide) (by decide) (by decide))

theorem amountStore (d : Domain l v k u ys m) (x : Address) :
    Domain l v k u ys (m.write64 (amount l v) x) ∧ (m.write64 (amount l v) x).read64 (amount l v) = x := by
  have r := d.table.room
  have f : Impact l v k .missing m (m.write64 (amount l v) x) := Gap.write r (j := 127) (by decide) x
  refine ⟨⟨d.toData.change f (by decide),f.vector r (by decide) rfl d.values,
    f.reduced r (by decide) d.reduced,d.gaps.before ((absent_size r.ready).trans (by decide : 64 ≤ 127))
      (by decide) x⟩,?_⟩
  exact Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots.same _ _ _

#print axioms Data.canonical
#print axioms Data.keep
#print axioms Data.change
#print axioms Domain.keep
#print axioms Domain.change
#print axioms Domain.stack
#print axioms amountKeep
#print axioms amountStore
end Crypto.Kzg.RecoverCellsAndKzgProofs.Short
