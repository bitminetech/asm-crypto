import Proofs.Ed25519PublicKey.RISCV64PowerInitialData

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.ARM64.Imported (address_delta)

private theorem baseOutsideData : ∀ i : Fin 32, 32 ≤ (BitVec.ofNat 64 i.val - 32#64).toNat := by
  decide +kernel

private theorem baseOutsideScratch : ∀ i : Fin 32, 64 ≤ (BitVec.ofNat 64 i.val + 64#64).toNat := by
  decide +kernel

theorem baseOutside (sp : Addr) (i : Fin 32) :
    32 ≤ (sp + BitVec.ofNat 64 i.val - (sp + 32#64)).toNat ∧
    64 ≤ (sp + BitVec.ofNat 64 i.val - (sp - 64#64)).toNat := by
  have arithmetic (a b : Addr) : sp + a - (sp + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      sp + a = a + sp := by ac_rfl
      _ = ((a - b) + b) + sp := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (sp + b) := by ac_rfl
  refine ⟨?_, ?_⟩
  · rw [arithmetic]
    exact baseOutsideData i
  · rw [BitVec.sub_eq_add_neg sp, arithmetic, BitVec.sub_eq_add_neg, BitVec.neg_neg]
    exact baseOutsideScratch i

set_option maxRecDepth 8192 in
theorem powerProbe_baseRead (s : CPU) (g : PowerRoundGeometry s) :
    powerBase (powerProbeResult s) = powerBase s := by
  have probe := exponentProbe_effect (powerSquared s)
  have squareStack := (powerSquare_product s g.squareEven).stack
  unfold powerBase
  rw [show (powerProbeResult s).reg 2#5 = s.reg 2#5 from probe.stack.trans squareStack]
  apply fieldAt_agrees
  intro i
  rw [show (powerProbeResult s).mem = _ from probe.memory]
  have outside := baseOutside (s.reg 2#5) i
  exact powerField_outside s (powerSquareEntry s) true (squareArgs s) g.squareEven _ outside.1 outside.2

set_option maxRecDepth 8192 in
theorem powerLoop_baseRead (s : CPU) (n : Nat) (g : ∀ i < n, PowerRoundGeometry (powerLoop s i)) :
    powerBase (powerLoop s n) = powerBase s := by
  unfold powerBase
  rw [powerLoop_stack s n g]
  apply fieldAt_agrees
  intro i
  have outside := baseOutside (s.reg 2#5) i
  exact powerLoop_outside s n _ g outside.1 outside.2

end Crypto.Ed25519.PublicKey.RISCV64
