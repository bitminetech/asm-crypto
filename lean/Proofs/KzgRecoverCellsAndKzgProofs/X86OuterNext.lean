import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterEnter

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


attribute [local irreducible] polynomial
open Crypto.X86_64 (byteView_read64 byteView_write64 read64_write64)
open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (other)

structure Back (c : Context) (s : Cpu) : Prop extends Access c .advance s where
  pc : s.rip = c.base + 770#64
  target : canonical (c.base + 482#64) = true

theorem Back.next (a : Back c s) (h : At l v u ys i s)
    (_hi : i < (absent v).size) (d : Holds l v (polynomial v (i+1)) (byteView s.mem)) :
    Head l v u ys (i+1) (run .advance s) ∧
    (run .advance s).rip = c.base + 482#64 := by
  have room := h.data.table.room
  have inc : index s + 1 = BitVec.ofNat 64 (i+1) := by rw [h.iter,BitVec.ofNat_add];rfl
  have ok : canonical (s.rip + (-288#64)) = true := by rw [a.pc,BitVec.add_assoc];exact a.target
  have same : Same s (run .advance s) := by
    rw [run,Control.advance s h.live ok,Control.increased s h.live]
    constructor <;> simp only [main,bank]
  have data : (run .advance s).mem = s.mem.writeSize .q (s.regs.get .rsp + 8#64) (index s + 1) := by
    rw [run,Control.advance s h.live ok,Control.increased s h.live];rfl
  obtain ⟨core,areas⟩ := h.toStateAt.store same 8 (by decide) _ data
  refine ⟨⟨⟨core,?_,?_⟩,?_⟩,?_⟩
  · rw [data,same.sp,byteView_read64,byteView_write64,other _ _ 8#64 24#64 _ (by decide +kernel),
      ← byteView_read64];exact h.length
  · rw [index,same.sp,data,read64_write64,inc]
  · intro j lt
    have sz := Short.size (show i+1 ≤ (absent v).size from _hi)
    have lim := Short.absent_size room.ready
    have valid := Short.valid (i := j) room (by omega)
    exact (Crypto.Kzg.BatchInverse.scalar_same valid.1 rfl ((areas .short).sub valid.2)).trans (d j lt)
  · rw [run,Control.advance s h.live ok]
    change s.rip + (-288#64) = _
    rw [a.pc,BitVec.add_assoc];rfl

#print axioms Back.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
