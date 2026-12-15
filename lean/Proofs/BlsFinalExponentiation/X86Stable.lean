import Proofs.BlsFinalExponentiation.X86Resources

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12CyclotomicPow.X86_64 (read64_agree)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)

def Stable (m n : Mem) (r : Region) := ∀ p, r.Contains p → m.read p = n.read p

variable {m n : Mem} {r : Region}

theorem Stable.word (same : Stable m n r) (valid : r.Valid) (off : Nat) (room : off + 8 ≤ r.bytes) :
    m.readSize .q (r.base + BitVec.ofNat 64 off) = n.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply read64_agree
  intro i
  apply same
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

theorem Stable.limbsAt (same : Stable m n r) (valid : r.Valid) (off : Nat) (room : off + 48 ≤ r.bytes) :
    readLimbs m (r.base + BitVec.ofNat 64 off) = readLimbs n (r.base + BitVec.ofNat 64 off) := by
  have step (i : Nat) (bound : i+8 ≤ 48) :
      m.readSize .q (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      n.readSize .q (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same.word valid _ (by omega)
  unfold readLimbs
  rw [same.word valid off (by omega),step 8 (by decide),step 16 (by decide),
    step 24 (by decide),step 32 (by decide),step 40 (by decide)]

theorem Stable.limbs (same : Stable m n r) (valid : r.Valid) (room : 48 ≤ r.bytes) :
    readLimbs m r.base = readLimbs n r.base := by
  simpa using same.limbsAt valid 0 room

theorem Stable.words (same : Stable m n r) (valid : r.Valid) (room : 48 ≤ r.bytes) :
    readWords (byteView m) r.base = readWords (byteView n) r.base := by
  rw [← limbs_view, ← limbs_view]
  exact same.limbs valid room

theorem Stable.word48 (same : Stable m n r) (valid : r.Valid) (room : 56 ≤ r.bytes) :
    m.readSize .q (r.base + 48#64) = n.readSize .q (r.base + 48#64) :=
  same.word valid 48 room

theorem pool_room (b : Bool) (s : Cpu) (op : BlsFp2MulStandard.Operation) :
    48 ≤ (BlsFp2MulStandard.X86_64.poolRegion b s op).bytes := by
  cases b <;> cases op <;> first | exact Nat.le_refl _ | exact (by change 48 ≤ 56; decide)

theorem pool_large (b : Bool) (s : Cpu) :
    56 ≤ (BlsFp2MulStandard.X86_64.poolRegion b s .multiply).bytes := by
  cases b <;> exact Nat.le_refl _

variable [FeatureProfile] {start : Cpu}

def Agree (start : Cpu) (m n : Mem) := ∀ p, Constant start p → m.read p = n.read p

end Crypto.BlsFinalExponentiation.X86_64
