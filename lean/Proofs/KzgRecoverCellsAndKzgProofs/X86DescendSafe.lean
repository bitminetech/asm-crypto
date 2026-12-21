import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendKeep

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

open Crypto.X86_64 (byteView_read64 byteView_write64)
open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (other)
open Crypto.HMACSHA256 (regionSlice_inside)

theorem Gate.test_preserved (h : Gate c .test s) (b : Bound l v u s i) (le : i ≤ 64) :
    Preserved l v u s (move .test s) := by
  obtain ⟨_,k,m⟩ := h.test b le
  apply Preserved.call (a := .short) b.room b.sp k _ (.inl rfl)
  rw [m]
  exact ⟨fun _ _ _ _ => rfl⟩

theorem Gate.back_preserved (h : Gate c .back s) (b : Bound l v u s i) (hi : 0 < i) :
    Preserved l v u s (move .back s) := by
  have same := (h.back b hi).2.2
  refine ⟨?_,fun t => t.stack same,?_,?_⟩
  · have ok : canonical (s.rip + (-77#64)) = true := by rw [h.pc,BitVec.add_assoc];exact h.target
    rw [move,Control.advance s h.live ok,Control.decreased s h.live]
    refine ⟨by simp only [bank],rfl,?_,?_⟩
    · simp only [byteView_read64,byteView_write64,Control.addr]
      rw [other _ _ 16#64 8#64 _ (by decide +kernel)]
    · simp only [byteView_read64,byteView_write64,Control.addr]
      rw [other _ _ 16#64 24#64 _ (by decide +kernel)]
  · have ok : canonical (s.rip + (-77#64)) = true := by rw [h.pc,BitVec.add_assoc];exact h.target
    have fit := b.room.space.room
    have part := Entrance.split fit
    have loc := FactorCall.location fit 16#64 (by decide)
    rw [move,Control.advance s h.live ok,Control.decreased s h.live]
    unfold Rows.Kept
    simp only [byteView_write64,Control.addr,b.sp]
    have sub := regionSlice_inside _ 16 8 part.localValid (by change 16 + 8 ≤ 40; decide)
    exact fun q hit => Crypto.BlsPairingCheck.outside_store _ _ loc.1 q
      (fun z => part.disjoint q ⟨sub q z,hit⟩)
  · intro a _ _ q hit
    exact same q (fun z => b.room.space.scratch q
      ⟨z,(Arena.usable b.room.space.valid b.room.ready a).inside q hit⟩)

theorem Trail.protect (h : Trail c l v u r xs s) (room : Table.Room l v (stack u))
    (sp : r.regs.get .rsp = (stack u).body) :
    Preserved l v u r s := by
  induction h with
  | start => exact .refl _ _ _ _
  | test _ g b le _ ih => exact ih.trans (g.test_preserved b le)
  | back _ g b hi _ ih => exact ih.trans (g.back_preserved b hi)
  | multiply _ ran frame ih =>
    exact ih.trans (.call room ((congrArg Registers.top ih.regs).trans sp) ran.back.2 frame (.inr rfl))
  | subtract _ ran frame ih =>
    exact ih.trans (.call room ((congrArg Registers.top ih.regs).trans sp) ran.back.2 frame (.inl rfl))
  | negate _ ran frame ih =>
    exact ih.trans (.call room ((congrArg Registers.top ih.regs).trans sp) ran.back.2 frame (.inl rfl))

#print axioms Gate.test_preserved
#print axioms Gate.back_preserved
#print axioms Trail.protect
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
