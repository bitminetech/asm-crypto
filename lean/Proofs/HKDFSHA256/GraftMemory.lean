import Proofs.HKDFSHA256.MemoryFrame

namespace Crypto.HKDFSHA256

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_byte read64_byte)

def graftWords (m : Arm64.Memory) (source : Address) (i : Nat) : Address :=
  m.read64 (source + BitVec.ofNat 64 (8 * i))

theorem graft_frame (m : Arm64.Memory) (src : Address) (dest : Region) (valid : dest.Valid)
    (size : dest.bytes = 32) {n : Nat} (fit : n ≤ 4) :
    MemoryFrame dest.Contains m (writeWords m dest.base (graftWords m src) n) := by
  intro p off
  apply writeWords_outside
  have h := caller_outside_delta dest valid p off
  omega

theorem graft_read (m : Arm64.Memory) (src : Address) (dest : Region) (valid : dest.Valid)
    (size : dest.bytes = 32) (outside : ∀ i : Fin 32, ¬ dest.Contains (src + BitVec.ofNat 64 i.val))
    {n : Nat} (fit : n ≤ 4) (i : Nat) (index : i < 4) :
    (writeWords m dest.base (graftWords m src) n).read64 (src + BitVec.ofNat 64 (8 * i)) =
      graftWords m src i := by
  apply (graft_frame m src dest valid size fit).read64
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact outside ⟨8 * i + j.val, by have := j.isLt; omega⟩

theorem graft_byte (m : Arm64.Memory) (src dest : Address) (i : Fin 32) :
    (writeWords m dest (graftWords m src) 4).read8 (dest + BitVec.ofNat 64 i.val) =
      m.read8 (src + BitVec.ofNat 64 i.val) := by
  let lane : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have bound := i.isLt
  have atWord : i.val / 8 < 4 := by omega
  have atByte : 8 * (i.val / 8) + lane.val = i.val := by dsimp [lane]; omega
  have h := (writeWords_byte m dest (graftWords m src) 4 (i.val / 8) lane atWord (by decide)).trans
    (read64_byte m (src + BitVec.ofNat 64 (8 * (i.val / 8))) lane)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, atByte] at h
  exact h

end Crypto.HKDFSHA256
