import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGapBranch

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

structure Rights (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) : Prop where
  test : ∀ i j s, Cursor c l v u ys i j s → At c .test s → i < 128 → j ≤ v.indices.length →
    Grants c .test s
  find : ∀ i j s, Cursor c l v u ys i j s → At c .find s → i < 128 → j < v.indices.length →
    Grants c .find s
  back : ∀ i j s, Cursor c l v u ys i j s → At c .back s → i < 128 → j < v.indices.length →
    Grants c .back s

theorem lengths (b : Block) (s : CPU) : (blockLog b s).length ≤ 4 := by
  cases b <;> exact of_decide_eq_true rfl

theorem blockPath (b : Block) (s : CPU) (pos : At c b s)
    (image : Installed c s) (grant : Grants c b s) : Path c s (blockLog b s) (move b s) :=
  replay b s pos image grant

theorem labels (_h : Cursor c l v u ys i j s) (_g : Cursor c l v w ys i j t)
    (pc : s.pc = t.pc) (_sp : u.reg 2 = w.reg 2) :
    blockLog .test s = blockLog .test t ∧ blockLog .back s = blockLog .back t :=
  Control.same_trace s t pc

attribute [local irreducible] move

theorem compare_trace (h : Cursor c l v u ys i j s) (g : Cursor c l v w ys i j t)
    (pc : s.pc = t.pc) :
    blockLog .find s = blockLog .find t := by
  rw [blockLog,blockLog,watch s,watch t,pc,h.position,g.position]

#print axioms lengths
#print axioms blockPath
#print axioms labels
#print axioms compare_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
