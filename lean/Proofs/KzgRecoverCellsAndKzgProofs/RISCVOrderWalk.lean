import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderMachine

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {i : Nat}

attribute [local irreducible] move

theorem walk (p : Permit c l v u) (q : Permit c l v w)
    (h : Passed c l v u s) (g : Passed c l v w t) :
    ∃ a b xs, Path c s xs a ∧ Path c t xs b ∧ xs.length ≤ 9 * v.indices.length + 2 ∧
      End c l v u w (remaining v 0) a b := by
  have same := (edges (h.pc.trans g.pc.symm)).1
  have left := blockPath .init _ h.pc h.image (p.start _ h)
  have right := blockPath .init _ g.pc g.image (q.start _ g)
  rw [← same] at right
  obtain ⟨a,ha⟩ := beginLoop h
  obtain ⟨b,hb⟩ := beginLoop g
  have start : (machine p q).head 0 (move .init s) (move .init t) := ⟨a,b,ha,hb⟩
  have size : 64 ≤ v.indices.length := h.ready.2.2.1
  obtain ⟨r,z,log,d,e,len,out⟩ := (machine p q).walk start (by omega)
  change Path c (move .init s) log r at d
  change Path c (move .init t) log z at e
  have n : (blockLog .init s).length ≤ 2 := lengths .init _
  exact ⟨_,_,_,left.append d,right.append e,by rw [List.length_append]; omega,out⟩

#print axioms walk
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
