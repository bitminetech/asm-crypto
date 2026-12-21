import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDescendKeep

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


theorem Gate.test_preserved (h : Gate c .test s) (b : Bound l v u s i) (le : i ≤ 64) :
    Preserved l v u s (move .test s) := by
  obtain ⟨_,k,m⟩ := h.test b le
  apply Preserved.call (a := .short) b.room k _ (.inl rfl)
  rw [m]
  exact ⟨fun _ _ _ _ => rfl⟩

theorem Gate.back_preserved (h : Gate c .back s) (b : Bound l v u s i) (hi : 0 < i) :
    Preserved l v u s (move .back s) := by
  have same := (h.back b hi).2.2
  refine ⟨?_,fun t => t.stack same,?_,?_⟩
  · rw [move,Control.advance]
    constructor <;> simp (config := {decide := true}) [bank,CPU.put,CPU.reg]
  · rw [move,Control.advance]
    exact fun _ _ => rfl
  · intro a _ _ q hit
    exact same q (fun z => b.room.space.scratch q
      ⟨z,(Arena.usable b.room.space.valid b.room.ready a).inside q hit⟩)

theorem Trail.protect (h : Trail c l v u r xs s) (room : Table.Room l v (stack u)) :
    Preserved l v u r s := by
  induction h with
  | start => exact .refl _ _ _ _
  | test _ g b le _ ih => exact ih.trans (g.test_preserved b le)
  | back _ g b hi _ ih => exact ih.trans (g.back_preserved b hi)
  | multiply _ ran frame ih =>
    exact ih.trans (.call room ran.back.2 frame (.inr rfl))
  | subtract _ ran frame ih =>
    exact ih.trans (.call room ran.back.2 frame (.inl rfl))
  | negate _ ran frame ih =>
    exact ih.trans (.call room ran.back.2 frame (.inl rfl))

#print axioms Gate.test_preserved
#print axioms Gate.back_preserved
#print axioms Trail.protect
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Descending
