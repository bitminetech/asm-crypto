import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Path Installed)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)
open Crypto.X86_64 (byteView)

open FactorCall (Current Scaled Bound Keep)
open Short (Partial Holds)
open Factor (product)

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : Cpu} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

theorem Gate.back (h : Gate c .back s) (b : Bound l v u s i) (hi : 0 < i) :
    (move .back s).rip = c.base + 644#64 ∧ Bound l v u (move .back s) (i-1) ∧
    Layout.StackOnly (stack u) (byteView s.mem) (byteView (move .back s).mem) := by
  have step : BitVec.ofNat 64 i - 1 = BitVec.ofNat 64 (i-1) := by
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [e,Nat.succ_eq_add_one,Nat.add_sub_cancel,BitVec.ofNat_add]
    bv_omega
  have ok : canonical (s.rip + (-77#64)) = true := by rw [h.pc,BitVec.add_assoc];exact h.target
  have ix : Control.index s = BitVec.ofNat 64 i := b.index
  rw [move,Control.advance s h.live ok,Control.decreased s h.live]
  refine ⟨?_,⟨b.room,b.sp,b.work,b.root,?_⟩,?_⟩
  · change s.rip + (-77#64) = _
    rw [h.pc,BitVec.add_assoc]
    rfl
  · change (s.mem.writeSize .q (Control.addr s) (Control.index s - 1)).readSize .q (Control.addr s) = _
    rw [Crypto.X86_64.read64_write64,ix]
    exact step
  · intro q off
    have loc := FactorCall.location b.room.space.room 16#64 (by decide)
    change (byteView (s.mem.writeSize .q (Control.addr s) (Control.index s - 1))).cells q = _
    rw [Crypto.X86_64.byteView_write64,Control.addr,b.sp]
    exact Crypto.BlsPairingCheck.outside_store _ _ loc.1 q
      (fun hit => off (Stack.local_in b.room.space.room q (loc.2 q hit)))

theorem Gate.reenter (h : Gate c .back s) (b : Bound l v u s i)
    (hi : 0 < i) (lim : i < p.size) (size : p.size ≤ 64)
    (digits : Partial l v p x (i-1) (byteView s.mem))
    (factor : residue (byteView s.mem) (area l v .factor).base = encodeValue x) :
    Current l v u p x (i-1) (move .back s) ∧ (move .back s).rip = c.base + 644#64 := by
  obtain ⟨pc,ret,frame⟩ := h.back b hi
  have same (a : Arena.Area) : Crypto.BlsMillerLoop.Unchanged (byteView s.mem) (byteView (move .back s).mem) (area l v a) :=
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
