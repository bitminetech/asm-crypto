import Proofs.Secp256k1Verify.Material
import Proofs.Secp256k1Verify.PointMemory

namespace Crypto.Secp256k1.Verify
open Arm64 (Memory)
open Crypto.Secp256k1.PublicKey (generator)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxHeartbeats 2000000

def fixedOffset : Nat → Nat
  | 0 => 768
  | 1 => 800
  | 2 => 96
  | 3 => 128
  | _ => 160

def fixedValue : Nat → Nat
  | 0 => 1
  | 1 => Sign.R2
  | 2 => generator.x.raw.val
  | 3 => generator.y.raw.val
  | _ => generator.z.raw.val

def Filled (m : Memory) (sp : BitVec 64) (k : Nat) :=
  ∀ i < k, (readLimbs m (sp + BitVec.ofNat 64 (fixedOffset i))).value = fixedValue i

theorem fixed_fit {k} (hk : k < 5) :
    96 ≤ fixedOffset k ∧ fixedOffset k + 32 ≤ 832 ∧
    (fixedOffset k + 32 ≤ 544 ∨ 640 ≤ fixedOffset k) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem fixed_apart {i k} (hk : k < 5) (hi : i < k) :
    fixedOffset i + 32 ≤ fixedOffset k ∨ fixedOffset k + 32 ≤ fixedOffset i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have g : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl|rfl <;> first | decide +kernel | omega

variable {m n : Memory} {sp table : BitVec 64} {depth i k off : Nat}

theorem Filled.next (h : Filled m sp k) (hk : k < 5)
    (write : BufferUpdate m n sp depth (fixedOffset k) 32)
    (val : (readLimbs n (sp + BitVec.ofNat 64 (fixedOffset k))).value = fixedValue k) :
    Filled n sp (k+1) := by
  intro j hj
  by_cases eq : j = k
  · exact eq.symm ▸ val
  have lt : j < k := by omega
  rw [write.word _ (fixed_fit (by omega : j < 5)).2.1 (fixed_apart hk lt)]
  exact h _ lt

theorem Filled.generator (h : Filled m sp 5) :
    Coordinates m (sp + 96#64) generator := by
  refine ⟨h 2 (by decide),?_,?_⟩
  · rw [BitVec.add_assoc];exact h 3 (by decide)
  · rw [BitVec.add_assoc];exact h 4 (by decide)

theorem table_separate (w : Space sp depth) (c : ClearRange sp depth table 464)
    (hi : i + 32 ≤ 464) (fit : off + 32 ≤ 832) :
    Sign.Separate32 (table + BitVec.ofNat 64 i) (sp + BitVec.ofNat 64 off) := by
  intro j
  rw [BitVec.add_assoc table,← BitVec.ofNat_add]
  have away := c (i+j.val) (by omega)
  rw [w.work_eq] at away
  have := w.upper
  bv_omega

end Crypto.Secp256k1.Verify
