import Proofs.KzgShiftVals.RISCVResources
import Proofs.KzgShiftVals.Arithmetic

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute loaded CodeGrants)
open Crypto.Kzg.FrMul.RISCV64 (program poolAddress constantRegion stackRegion leftRegion
  rightRegion resultRegion SerialResult Footprints)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

private theorem pool_fixed {base : Addr} (c : Invocation base) (p : Addr) (h : (poolArea base).Contains p) :
    ¬(scope base c.cpu c.n).exclusive p :=
  c.separated p (Or.inr (Or.inl h))

theorem child_operands {base : Addr} (c : Invocation base) (s : CPU)
    (pc : s.pc = multiplyBase base) (sp : s.reg 2#5 = (localPower c.cpu).base)
    (memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive)
    (left : ReadWindow s (leftRegion s)) (right : ReadWindow s (rightRegion s))
    (out : WriteWindow s (resultRegion s))
    (safeL : (stackRegion s).Disjoint (leftRegion s))
    (safeR : (stackRegion s).Disjoint (rightRegion s))
    (safeOut : (stackRegion s).Disjoint (resultRegion s))
    (bound : (readLimbs s.mem (rightRegion s).base).value < Crypto.Kzg.FrSub.modulus) :
    Footprints s ∧ Crypto.Kzg.FrMul.RISCV64.Inputs s ∧ Crypto.Kzg.FrMul.RISCV64.CallGrants s := by
  have pool : poolAddress s = (poolArea base).base := by
    rw [poolAddress, pc]
    rfl
  have exactPool : constantRegion s = poolArea base := congrArg (fun p => (⟨p, 40⟩ : Region)) pool
  have allowed : ReadWindow s (constantRegion s) := by
    rw [exactPool]
    exact ⟨c.poolValid, c.poolAlign, fun p h => memory.readings p 1 (c.poolRead p h)⟩
  have stack := child_rights c memory sp
  have separate : (stackRegion s).Disjoint (constantRegion s) := by
    rw [child_at c s sp, exactPool]
    exact fun p h => pool_fixed c p h.2 (Or.inl (child_member c p h.1))
  have limbs : readLimbs s.mem (poolArea base).base = Crypto.Kzg.FrSub.modulusWords :=
    (memory.read_scalar c.poolValid (by decide : 32 ≤ 40) (pool_fixed c)).trans c.constants
  have inverse : s.mem.read64 ((poolArea base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse := by
    refine Eq.trans ?_ c.inverse
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have here := caller_region_contains_offset (poolArea base) c.poolValid (32 + i.val)
      (by change 32 + i.val < 40; omega)
    exact memory.untouched _ (pool_fixed c _ here)
  have apart : (stackRegion s).Disjoint (poolArea base) := exactPool ▸ separate
  exact ⟨⟨stack.1.valid, out.valid, left.valid, right.valid, allowed.valid, safeOut, safeL, safeR, separate⟩,
    product_inputs s (poolArea base) (rightRegion s) pool rfl stack.1.valid c.poolValid right.valid
      apart safeR (by change 40 ≤ 40; decide) (by change 32 ≤ 32; decide) limbs inverse bound,
    product_grants s left right allowed out stack.1 stack.2⟩

theorem execute_product {base : Addr} (c : Invocation base) (s : CPU)
    (pc : s.pc = multiplyBase base) (sp : s.reg 2#5 = (localPower c.cpu).base)
    (image : loaded (Image.bytes .product) (Image.address base .product) s)
    (rights : CodeGrants (Image.bytes .product) (Image.address base .product) s)
    (memory : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive)
    (left : ReadWindow s (leftRegion s)) (right : ReadWindow s (rightRegion s))
    (out : WriteWindow s (resultRegion s))
    (safeL : (stackRegion s).Disjoint (leftRegion s))
    (safeR : (stackRegion s).Disjoint (rightRegion s))
    (safeOut : (stackRegion s).Disjoint (resultRegion s))
    (a b : Fr) (valueL : (readLimbs s.mem (leftRegion s).base).value = encodeValue a)
    (valueR : (readLimbs s.mem (rightRegion s).base).value = encodeValue b) :
    ∃ answer, Path base s (Crypto.Poly1305.RISCV64.observations program s) (execute program s) ∧ SerialResult s (execute program s) answer ∧
      (readLimbs (execute program s).mem (resultRegion s).base).value = encodeValue (a * b) ∧
      MemoryChange s.mem (execute program s).mem
        (fun p => (stackRegion s).Contains p ∨ (resultRegion s).Contains p) := by
  have bound : (readLimbs s.mem (rightRegion s).base).value < Crypto.Kzg.FrSub.modulus := by
    rw [valueR]
    exact Crypto.Kzg.FrInverse.encoded_canonical b
  obtain ⟨regions, inputs, data⟩ := child_operands c s pc sp memory left right out safeL safeR safeOut bound
  obtain ⟨answer, replay, result⟩ := product_replay s pc image rights data inputs
  exact ⟨answer, replay, result, product_result regions result a b valueL valueR, product_frame regions result⟩

end Crypto.Kzg.ShiftVals.RISCV64
