import Proofs.KzgRecoverCellsAndKzgProofs.Data

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
namespace Arena

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (Usable slot)
open Crypto.HMACSHA256 (regionSlice)
open BatchResult (required)

inductive Area where
  | evaluations | extended | roots | coefficients | values | reciprocals
  | reduced | short | missing | factor | temporary | rvTemporary
  deriving DecidableEq

def offset : Area → Nat
  | .evaluations => 0
  | .extended => 262144
  | .roots => 524288
  | .coefficients => 786432
  | .values => 1048576
  | .reciprocals => 1310720
  | .reduced => 1572864
  | .short => 1576960
  | .missing => 1581056
  | .factor => 1582080
  | .temporary => 1582112
  | .rvTemporary => 1582144

def bytes : Area → Nat
  | .reduced => 4096
  | .short => 2080
  | .missing => 1024
  | .factor | .temporary | .rvTemporary => 32
  | _ => 262144

def area (l : Layout) (v : Input) (k : Area) := slot (l.scratch v) (offset k) (bytes k)

theorem fit (k : Area) : 8 + offset k + bytes k ≤ required 0 ∧ offset k % 8 = 0 := by
  cases k <;> decide

theorem order (a b : Area) (diff : a ≠ b) :
    offset a + bytes a ≤ offset b ∨ offset b + bytes b ≤ offset a := by
  cases a <;> cases b <;> first | exact absurd rfl diff | decide

variable {l : Layout} {v : Input}

theorem usable (h : l.Valid v) (ok : Ready v) (k : Area) :
    Usable (l.scratch v) (offset k) (bytes k) :=
  (h.workspace ok.space).usable _ _ (fit k).2 ((fit k).1.trans ok.space)

theorem separate (h : l.Valid v) (ok : Ready v) {a b : Area} (diff : a ≠ b) :
    (area l v a).Disjoint (area l v b) := by
  have g := h.workspace ok.space
  rcases order a b diff with ab | ba
  · exact g.separate ab ((fit b).1.trans ok.space)
  · exact fun q hit => g.separate ba ((fit a).1.trans ok.space) q hit.symm

theorem base (l : Layout) (v : Input) (a : Area) :
    (area l v a).base = l.work + 8#64 + BitVec.ofNat 64 (offset a) := by
  simp only [area,slot,regionSlice,Layout.scratch,BitVec.ofNat_add,BitVec.add_assoc]

#print axioms fit
#print axioms order
#print axioms usable
#print axioms separate
#print axioms base
end Arena
end Crypto.Kzg.RecoverCellsAndKzgProofs
