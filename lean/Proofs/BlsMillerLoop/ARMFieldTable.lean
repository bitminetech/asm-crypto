import Proofs.BlsMillerLoop.ARMPointTable

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFp12Square.ARM64 (pool constants squared ConstantValues)
open Crypto.BlsFp12MulLineStandard.ARM64 (scalarPool constantPool mulConstants)

/-- Immutable image and pool data needed by accumulator squaring. -/
structure SquareTable (b : Buffers) (k : Stack) (base : Word) (m : Arm64.Memory) : Prop where
  code : ∀ i, Protected b k (BlsFp12Square.ARM64.codeArea (squareBase base) i)
  aligned : (squareBase base).toNat % 8 = 0
  pools : ∀ op, Protected b k (pool (squareBase base) op)
  addresses : ∀ op, (pool (squareBase base) op).base.toNat % 8 = 0
  wide : Protected b k (squared (squareBase base))
  values : ConstantValues (squareBase base) m

structure LineTable (b : Buffers) (k : Stack) (base : Word) (m : Arm64.Memory) : Prop where
  code : ∀ i, Protected b k (BlsFp12MulLineStandard.ARM64.codeArea (lineBase base) i)
  aligned : (lineBase base).toNat % 8 = 0
  pools : ∀ op, Protected b k (scalarPool (lineBase base) op)
  addresses : ∀ op, (scalarPool (lineBase base) op).base.toNat % 8 = 0
  product : Protected b k (constantPool (lineBase base))
  wide : Protected b k (mulConstants (lineBase base))
  scalar : ∀ op, readWords m (scalarPool (lineBase base) op).base = modulusWords
  value : readWords m (constantPool (lineBase base)).base = modulusWords
  inverse : m.read64 ((constantPool (lineBase base)).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  squaredValue : pack (BlsFp2Mul.ARM64.readWords m (mulConstants (lineBase base)).base 12) =
    modulus * modulus

variable {b : Buffers} {k : Stack} {base p : Word} {m n : Arm64.Memory}

theorem SquareTable.noWrite (t : SquareTable b k base m) (w : written b k.full p) :
    ¬BlsFp12Square.ARM64.constantMember (squareBase base) p := by
  rintro ((wide|mul|⟨op,h⟩)|⟨op,h⟩)
  · exact t.wide.outside p w wide
  · exact (t.pools .product).outside p w mul
  · exact (t.pools (.multiply op)).outside p w h
  · exact (t.pools op).outside p w h

theorem LineTable.noWrite (t : LineTable b k base m) (w : written b k.full p) :
    ¬BlsFp12MulLineStandard.ARM64.constantMember (lineBase base) p := by
  rintro (wide|mul|⟨op,h⟩)
  · exact t.wide.outside p w wide
  · exact t.product.outside p w mul
  · exact (t.pools op).outside p w h

theorem SquareTable.current (t : SquareTable b k base m) (h : Preserves b k m n) :
    ConstantValues (squareBase base) n := by
  have c : Protected b k (constants (squareBase base)) := t.pools .product
  refine ⟨?_,?_,(c.inv (Nat.le_refl 56) h).trans t.values.inverseValue,
    (congrArg pack (t.wide.wide rfl h)).trans t.values.squareValue⟩
  · intro op
    apply Eq.trans _ (t.values.moduli op)
    apply (t.pools op).field _ h
    cases op with
    | product => exact (by decide : 48 ≤ 56)
    | rotate hi => cases hi <;> exact Nat.le_refl 48
    | multiply op => cases op <;> exact Nat.le_refl 48
    | _ => exact Nat.le_refl 48
  · rw [← t.values.modulusValue]
    apply congrArg pack
    have v := c.valid
    have size : 56 ≤ (constants (squareBase base)).bytes := Nat.le_refl 56
    generalize constants (squareBase base) = r at v c size ⊢
    change r.base.toNat + r.bytes ≤ 2^64 at v
    apply BlsFp2Mul.ARM64.readWords_of_cells
    · change r.base.toNat + 48 ≤ 2^64
      omega
    intro p hit
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 48 at hit
    exact c.stable h p ⟨hit.1,by omega⟩

theorem LineTable.current (t : LineTable b k base m) (h : Preserves b k m n) :
    LineTable b k base n := by
  refine ⟨t.code,t.aligned,t.pools,t.addresses,t.product,t.wide,?_,
    (t.product.field (by decide : 48 ≤ 56) h).trans t.value,
    (t.product.inv (Nat.le_refl 56) h).trans t.inverse,
    (congrArg pack (t.wide.wide rfl h)).trans t.squaredValue⟩
  intro op
  exact ((t.pools op).field (by cases op <;> exact Nat.le_refl 48) h).trans (t.scalar op)

#print axioms SquareTable.noWrite
#print axioms LineTable.noWrite
#print axioms SquareTable.current
#print axioms LineTable.current

end Crypto.BlsMillerLoop.ARM64
