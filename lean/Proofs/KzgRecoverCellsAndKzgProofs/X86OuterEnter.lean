import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterStack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}


open Crypto.X86_64 (byteView_read64 byteView_write64 read64_write64)
open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (other)

attribute [local irreducible] run polynomial Vanishing.root key

theorem Shifted.enter {hi : i < (absent v).size} (h : Shifted l v u ys i hi s)
    (pc : s.rip = c.base + 634#64) :
    let t := run .count s
    At l v u ys i t ∧
    FactorCall.Current l v u (polynomial v i) (Vanishing.root (key v i hi)) i t ∧
    t.rip = c.base + 644#64 := by
  obtain ⟨k,m,root,pos⟩ := count s h.live
  have room := h.data.table.room
  have sz := Short.size hi.le
  have lim := Short.absent_size room.ready
  have size : (polynomial v i).size ≤ 64 := by omega
  obtain ⟨core,areas⟩ := h.toStateAt.store k 16 (by decide) _ m
  have next : At l v u ys i (run .count s) := by
    refine ⟨core,?_,?_⟩
    · rw [m,k.sp,byteView_read64,byteView_write64,other _ _ 16#64 24#64 _ (by decide +kernel),← byteView_read64]
      exact h.length
    · rw [index,m,k.sp,byteView_read64,byteView_write64,other _ _ 16#64 8#64 _ (by decide +kernel),← byteView_read64]
      exact h.iter
  have ix : (run .count s).mem.readSize .q ((run .count s).regs.get .rsp + 16#64) = index s := by
    rw [m,k.sp,read64_write64]
  refine ⟨next,⟨⟨room,next.sp,next.work,root.trans h.root,ix.trans h.iter⟩,
    size,by omega,?_,?_⟩,?_⟩
  · exact (Crypto.Kzg.BatchInverse.scalar_same
      (Arena.usable room.space.valid room.ready .factor).valid rfl (areas .factor)).trans h.factor
  · intro j lt
    have ok := Short.valid (i := j) room (by omega)
    exact (Crypto.Kzg.BatchInverse.scalar_same ok.1 rfl ((areas .short).sub ok.2)).trans (h.partials j lt)
  · rw [pos,pc,BitVec.add_assoc];rfl

theorem complete {hi : i < (absent v).size} (a : At l v u ys i s)
    (h : Descending.End c l v u s (polynomial v i) (Vanishing.root (key v i hi)) xs t) :
    At l v u ys i t ∧ Holds l v (polynomial v (i+1)) (byteView t.mem) :=
  ⟨a.descend h.trail,by rw [Short.step hi,← show key v i hi = (absent v)[i] by unfold key; rfl];exact h.data⟩

#print axioms Shifted.enter
#print axioms complete
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
