import Proofs.BlsKeyCacheFill.Writeback

namespace Crypto.BlsKeyCacheFill

open Crypto.Baseline (Region Address)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

structure Buffers (dst src : Word) (size : Nat) : Prop where
  target : (copiedRegion dst size).Valid
  source : (copiedRegion src size).Valid
  apart : (copiedRegion dst size).Disjoint (copiedRegion src size)

variable {r : Request} {i : Nat} {src : Word} {stack : Region}

theorem key_buffers (v : r.Valid) (hi : r.active i) :
    Buffers ((r.slot i).base+8#64) (r.input i).base 6 := by
  have fit : 8 + 48 ≤ (r.slot i).bytes := by change 8+48 ≤ 152; decide
  refine ⟨regionSlice_valid _ 8 48 (v.slot_valid hi) fit,v.input_valid hi,?_⟩
  intro p hp
  exact v.keysApart i hi p ⟨hp.2,v.slot_inside hi p (regionSlice_inside _ 8 48 (v.slot_valid hi) fit p hp.1)⟩

theorem point_buffers (v : r.Valid) (hi : r.active i) (apart : Apart r stack)
    (temp : (⟨src,96⟩ : Region).Valid)
    (inside : ∀ p, (⟨src,96⟩ : Region).Contains p → stack.Contains p) :
    Buffers ((r.slot i).base+56#64) src 12 := by
  have fit : 56 + 96 ≤ (r.slot i).bytes := by change 56+96 ≤ 152; decide
  refine ⟨regionSlice_valid _ 56 96 (v.slot_valid hi) fit,temp,?_⟩
  intro p hp
  exact apart.1 p ⟨v.slot_inside hi p (regionSlice_inside _ 56 96 (v.slot_valid hi) fit p hp.1),inside p hp.2⟩

structure CopyAccess (m : Arm64.Memory) (dst src : Word) (size : Nat) : Prop where
  read : ∀ i : Fin size, m.canRead (src + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin size, m.canWrite (dst + BitVec.ofNat 64 (8 * i.val)) 8 = true

end Crypto.BlsKeyCacheFill
