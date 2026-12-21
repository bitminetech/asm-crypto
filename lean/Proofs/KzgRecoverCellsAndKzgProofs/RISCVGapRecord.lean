import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGapStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : CPU} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

structure Supply (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) : Prop
    extends Rights c l v u ys where
  init : ∀ s, Start c l v u ys s → Grants c .init s
  reset : ∀ i s, Head c l v u ys i s → i < 128 → Grants c .reset s
  store : ∀ i s, Row c l v u ys i s → At c .save s → i < 128 → present v i 0 = false →
    Grants c .save s
  advance : ∀ i s, Saved c l v u ys i s → i < 128 → Grants c .next s

attribute [local irreducible] move gaps present

theorem record (p : Supply c l v u ys) (q : Supply c l v w ys)
    (lt : i < 128)
    (left : Result c l v u ys i 0 s) (right : Result c l v w ys i 0 t) :
    ∃ xs m n, Path c s xs m ∧ Path c t xs n ∧ Saved c l v u ys i m ∧ Saved c l v w ys i n ∧
      xs.length ≤ 4 := by
  obtain ⟨h,a⟩ := left
  obtain ⟨g,b⟩ := right
  by_cases yes : present v i 0 = true
  · rw [if_pos yes] at a b
    exact ⟨[],_,_,.nil _,.nil _,h.skip a yes,g.skip b yes,by decide⟩
  rw [if_neg yes] at a b
  have no := Bool.eq_false_iff.mpr yes
  have r := p.store i s h a lt no
  have d := q.store i t g b lt no
  have same := save_trace s t (a.trans b.symm)
    (h.destination.trans g.destination.symm)
  have one := blockPath .save s a h.image r
  have two := blockPath .save t b g.image d
  rw [← same] at two
  exact ⟨_,_,_,one,two,h.write a lt no r,g.write b lt no d,lengths .save s⟩

#print axioms record
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
