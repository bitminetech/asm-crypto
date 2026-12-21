import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDescendGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Descending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Path Installed)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)

open FactorCall (Current Scaled Bound Keep)
open Short (Partial Holds)
open Factor (product)

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : CPU} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

theorem Gate.back (h : Gate c .back s) (b : Bound l v u s i) (hi : 0 < i) :
    (move .back s).pc = c.base + 540#64 ∧ Bound l v u (move .back s) (i-1) ∧
    Layout.StackOnly (stack u) s.mem (move .back s).mem := by
  have step : BitVec.ofNat 64 i - 1 = BitVec.ofNat 64 (i-1) := by
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [e,Nat.succ_eq_add_one,Nat.add_sub_cancel,BitVec.ofNat_add]
    bv_omega
  rw [move,Control.advance]
  refine ⟨?_,⟨b.room,?_,?_,?_,?_,?_⟩,fun _ _ => rfl⟩
  · change s.pc + (-64#64) = _
    rw [h.pc,BitVec.add_assoc]
    rfl
  · simpa [CPU.put,CPU.reg] using b.sp
  · simpa [CPU.put,CPU.reg] using b.work
  · simpa [CPU.put,CPU.reg] using b.root
  · simpa [CPU.put,CPU.reg] using (congrArg (· - 1) b.index).trans step
  · simpa [CPU.put,CPU.reg] using b.ptr

theorem Gate.reenter (h : Gate c .back s) (b : Bound l v u s i)
    (hi : 0 < i) (lim : i < p.size) (size : p.size ≤ 64)
    (digits : Partial l v p x (i-1) s.mem)
    (factor : residue s.mem (area l v .factor).base = encodeValue x) :
    Current l v u p x (i-1) (move .back s) ∧ (move .back s).pc = c.base + 540#64 := by
  obtain ⟨pc,ret,frame⟩ := h.back b hi
  have same (a : Arena.Area) : Crypto.BlsMillerLoop.Unchanged s.mem (move .back s).mem (area l v a) :=
    fun q hit => frame q (fun z => b.room.space.scratch q
      ⟨z,(Arena.usable b.room.space.valid b.room.ready a).inside q hit⟩)
  refine ⟨⟨ret,size,by omega,?_,?_⟩,pc⟩
  · exact (Crypto.Kzg.BatchInverse.scalar_same
      (Arena.usable b.room.space.valid b.room.ready .factor).valid rfl (same .factor)).trans factor
  · intro j lt
    have ok := Short.valid (i := j) b.room (by omega)
    exact (Crypto.Kzg.BatchInverse.scalar_same ok.1 rfl ((same .short).sub ok.2)).trans (digits j lt)

#print axioms Gate.back
#print axioms Gate.reenter
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Descending
