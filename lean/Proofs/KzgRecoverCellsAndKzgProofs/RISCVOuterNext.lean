import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterEnter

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


attribute [local irreducible] polynomial

structure Back (c : Context) (s : CPU) : Prop extends Access c .advance s where
  pc : s.pc = c.base + 648#64

theorem Back.next (a : Back c s) (h : At l v u ys i s)
    (_hi : i < (absent v).size) (d : Holds l v (polynomial v (i+1)) s.mem) :
    Head l v u ys (i+1) (run .advance s) ∧
    (run .advance s).pc = c.base + 424#64 := by
  have room := h.data.table.room
  have inc : index s + 1 = BitVec.ofNat 64 (i+1) := by rw [h.iter,BitVec.ofNat_add];rfl
  obtain ⟨k,pc,data⟩ := Control.advance s
  have same := fixed k
  obtain ⟨core,areas⟩ := h.toStateAt.store same _ data
  refine ⟨⟨⟨core,same.limit.trans h.length,?_,same.short.trans h.short,
    same.missing.trans h.missing⟩,?_⟩,?_⟩
  · rw [index,same.sp,data,Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots.same,inc]
  · intro j lt
    have sz := Short.size (show i+1 ≤ (absent v).size from _hi)
    have lim := Short.absent_size room.ready
    have valid := Short.valid (i := j) room (by omega)
    exact (Crypto.Kzg.BatchInverse.scalar_same valid.1 rfl ((areas .short).sub valid.2)).trans (d j lt)
  · rw [pc,a.pc,BitVec.add_assoc];rfl

#print axioms Back.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
