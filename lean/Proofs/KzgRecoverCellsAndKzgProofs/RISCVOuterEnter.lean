import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterStack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}



attribute [local irreducible] run polynomial Vanishing.root key

theorem Shifted.enter {hi : i < (absent v).size} (h : Shifted l v u ys i hi s)
    (pc : s.pc = c.base + 538#64) :
    let t := run .count s
    At l v u ys i t ∧
    FactorCall.Current l v u (polynomial v i) (Vanishing.root (key v i hi)) i t ∧
    t.pc = c.base + 540#64 := by
  obtain ⟨k,m,root,ix,pos⟩ := count s
  have room := h.data.table.room
  have sz := Short.size hi.le
  have lim := Short.absent_size room.ready
  have size : (polynomial v i).size ≤ 64 := by omega
  have next := h.toAt.move k m
  refine ⟨next,⟨⟨room,next.sp,next.work,root.trans h.root,ix.trans h.iter,next.short⟩,
    size,by omega,?_,?_⟩,?_⟩
  · rw [m];exact h.factor
  · rw [m];exact h.partials
  · rw [pos,pc,BitVec.add_assoc];rfl

theorem complete {hi : i < (absent v).size} (a : At l v u ys i s)
    (h : Descending.End c l v u s (polynomial v i) (Vanishing.root (key v i hi)) xs t) :
    At l v u ys i t ∧ Holds l v (polynomial v (i+1)) t.mem :=
  ⟨a.descend h.trail,by rw [Short.step hi,← show key v i hi = (absent v)[i] by unfold key; rfl];exact h.data⟩

#print axioms Shifted.enter
#print axioms complete
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
