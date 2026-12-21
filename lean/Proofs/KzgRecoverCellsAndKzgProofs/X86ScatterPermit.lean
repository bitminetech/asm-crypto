import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterInit
import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterCopied

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)
open Crypto.X86_64 (byteView byteView_read64)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : Cpu} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

structure Permit (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) : Prop where
  done : canonical (c.base + 322#64) = true
  loop : canonical (c.base + 274#64) = true
  init : ∀ s, Clear.Empty c l v u ys s → Grants c .init s
  test : ∀ i s, Cursor c l v u ys i s → At c .test s → i ≤ v.indices.length → Grants c .test s
  lookup : ∀ i s, Cursor c l v u ys i s → At c .lookup s → i < v.indices.length →
    Grants c .lookup s
  args : ∀ i s, Cursor c l v u ys i s → At c .args s → i < v.indices.length → Grants c .args s
  copy : ∀ i s, Cursor c l v u ys i s → ∀ lt : i < v.indices.length,
    Move.Cursor .cell c (start l v i) (stop l v (indexValue v.indices[i])) 2048 s →
    Move.Rights c (start l v i) (stop l v (indexValue v.indices[i])) 2048 s
  back : ∀ i s, Stage c l v u ys (i+1) s → At c .back s → i < v.indices.length → Grants c .back s

theorem lengths (b : Block) (s : Cpu) : (blockLog b s).length ≤ 6 := by
  cases b <;> exact of_decide_eq_true rfl

theorem sync (h : Stage c l v u ys i s) (g : Stage c l v w ys i t)
    (pc : s.rip = t.rip) (sp : u.regs.get .rsp = w.regs.get .rsp) (_ix : (s.regs.get .rdx).toNat = (t.regs.get .rdx).toNat) :
    blockLog .test s = blockLog .test t ∧ blockLog .back s = blockLog .back t :=
  Control.same_trace s t h.live g.live pc (h.toHeld.stackEq g.toHeld sp)

attribute [local irreducible] found args

theorem read_trace (h : Cursor c l v u ys i s) (g : Cursor c l v w ys i t)
    (pc : s.rip = t.rip) :
    blockLog .lookup s = blockLog .lookup t := by
  rw [blockLog,blockLog,lookup_trace s,lookup_trace t,pc,h.position,g.position]

theorem blockPath (b : Block) (s : Cpu) (pos : At c b s)
    (image : Installed c s) (grant : Grants c b s) : Path c s (blockLog b s) (move b s) :=
  replay b s pos image grant

#print axioms lengths
#print axioms sync
#print axioms read_trace
#print axioms blockPath
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
