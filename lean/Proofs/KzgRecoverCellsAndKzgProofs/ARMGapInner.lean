import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapBranch

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

structure Rights (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) : Prop where
  test : ∀ i j s, Cursor c l v u ys i j s → At c .test s → i < 128 → j ≤ v.indices.length →
    Grants c .test s
  find : ∀ i j s, Cursor c l v u ys i j s → At c .find s → i < 128 → j < v.indices.length →
    Grants c .find s ∧ s.mem.canRead (slot s) 8 = true
  back : ∀ i j s, Cursor c l v u ys i j s → At c .back s → i < 128 → j < v.indices.length →
    Grants c .back s

theorem lengths (b : Block) (s : State) : (blockLog b s).length ≤ 4 := by
  cases b <;> exact of_decide_eq_true rfl

theorem blockPath (b : Block) (s : State) (pos : At c b s)
    (image : Installed c s) (grant : Grants c b s) : Path c s (blockLog b s) (move b s) :=
  replay b s pos image grant

theorem labels (h : Cursor c l v u ys i j s) (g : Cursor c l v w ys i j t)
    (pc : s.pc = t.pc) (sp : u.sp = w.sp) :
    blockLog .test s = blockLog .test t ∧ blockLog .back s = blockLog .back t :=
  Control.same_trace s t pc (h.toHeld.stackEq g.toHeld sp)
    (BitVec.toNat_inj.mp (h.index.trans g.index.symm)) (BitVec.toNat_inj.mp (h.size.trans g.size.symm))

attribute [local irreducible] move

theorem compare_trace (h : Cursor c l v u ys i j s) (g : Cursor c l v w ys i j t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (lt : j < v.indices.length)
    (a : s.mem.canRead (slot s) 8 = true) (b : t.mem.canRead (slot t) 8 = true) :
    blockLog .find s = blockLog .find t := by
  rw [blockLog,blockLog,watch s a,watch t b,(effect s a).2.2,(effect t b).2.2,sp,pc,h.position,g.position]
  simp only [h.decision lt,g.decision lt]

#print axioms lengths
#print axioms blockPath
#print axioms labels
#print axioms compare_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
