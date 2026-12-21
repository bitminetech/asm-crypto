import Proofs.KzgRecoverCellsAndKzgProofs.X86GapBranch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)
open Crypto.X86_64 (byteView byteView_read64)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : Cpu} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

structure Rights (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) : Prop where
  save : canonical (c.base + 396#64) = true
  next : canonical (c.base + 408#64) = true
  loop : canonical (c.base + 377#64) = true
  test : ∀ i j s, Cursor c l v u ys i j s → At c .test s → i < 128 → j ≤ v.indices.length →
    Grants c .test s
  find : ∀ i j s, Cursor c l v u ys i j s → At c .find s → i < 128 → j < v.indices.length →
    Grants c .find s
  back : ∀ i j s, Cursor c l v u ys i j s → At c .back s → i < 128 → j < v.indices.length →
    Grants c .back s

theorem lengths (b : Block) (s : Cpu) : (blockLog b s).length ≤ 4 := by
  cases b <;> exact of_decide_eq_true rfl

theorem blockPath (b : Block) (s : Cpu) (pos : At c b s)
    (image : Installed c s) (grant : Grants c b s) : Path c s (blockLog b s) (move b s) :=
  replay b s pos image grant

theorem labels (h : Cursor c l v u ys i j s) (g : Cursor c l v w ys i j t)
    (pc : s.rip = t.rip) (sp : u.regs.get .rsp = w.regs.get .rsp) :
    blockLog .test s = blockLog .test t ∧ blockLog .back s = blockLog .back t :=
  Control.same_trace s t h.live g.live pc (h.toHeld.stackEq g.toHeld sp)

attribute [local irreducible] move

theorem compare_trace (h : Cursor c l v u ys i j s) (g : Cursor c l v w ys i j t)
    (pc : s.rip = t.rip) :
    blockLog .find s = blockLog .find t := by
  rw [blockLog,blockLog,watch s h.live,watch t g.live,pc,h.position,g.position]

#print axioms lengths
#print axioms blockPath
#print axioms labels
#print axioms compare_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
