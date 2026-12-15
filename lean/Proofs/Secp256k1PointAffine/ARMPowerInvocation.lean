import Proofs.Secp256k1PointAffine.ARMPower
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Mul.ARM64 (view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs wordAt)
open Crypto.Secp256k1.ModPow.ARM64 (Invocation scopeAt wrapperCode multiplierCode stack leftInput publicInput
  constants destination modulusValue inverseWord originalBase exponentInput)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModMul (Modulus)

set_option maxRecDepth 18000

private theorem power_code_length (base : BitVec 64) :
    (Crypto.Secp256k1.ModPow.ARM64.imageAt base .exponentiate).code.length = (wrapperCode base).bytes := rfl

private theorem multiply_code_length (base : BitVec 64) :
    (Crypto.Secp256k1.ModPow.ARM64.imageAt base .multiply).code.length = (multiplierCode base).bytes := rfl

structure PowerReady (base : BitVec 64) (s : State) : Prop where
  pc : s.pc = powerBase base
  alive : s.status = .Running
  code : (imageAt base (.leaf .exponentiate)).CodeLoaded s.mem
  child : (imageAt base (.leaf .multiply)).CodeLoaded s.mem
  validCode : (wrapperCode (powerBase base)).Valid
  validChild : (multiplierCode (powerBase base)).Valid
  stackSize : 192 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  baseAlignment : (leftInput s).base.toNat % 8 = 0
  exponentAlignment : (publicInput s).base.toNat % 8 = 0
  tableAlignment : (constants s).base.toNat % 8 = 0
  outputAlignment : (destination s).base.toNat % 8 = 0
  baseValid : (leftInput s).Valid
  exponentValid : (publicInput s).Valid
  tableValid : (constants s).Valid
  outputValid : (destination s).Valid
  stackBase : (stack s).Disjoint (leftInput s)
  stackExponent : (stack s).Disjoint (publicInput s)
  stackTable : (stack s).Disjoint (constants s)
  stackOutput : (stack s).Disjoint (destination s)
  stackCode : (stack s).Disjoint (wrapperCode (powerBase base))
  stackChild : (stack s).Disjoint (multiplierCode (powerBase base))
  outputBase : (destination s).Disjoint (leftInput s)
  outputExponent : (destination s).Disjoint (publicInput s)
  outputTable : (destination s).Disjoint (constants s)
  outputCode : (destination s).Disjoint (wrapperCode (powerBase base))
  outputChild : (destination s).Disjoint (multiplierCode (powerBase base))
  stackRead : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true
  baseRead : ∀ p, (leftInput s).Contains p → s.mem.canRead p 1 = true
  expRead : ∀ p, (publicInput s).Contains p → s.mem.canRead p 1 = true
  tableRead : ∀ p, (constants s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (destination s).Contains p → s.mem.canWrite p 1 = true
  modulo : Modulus (modulusValue s) (inverseWord s)
  baseReduced : originalBase s < modulusValue s
  tableOne : (readLimbs s.mem (s.readReg64 .x2 + 40#64)).value = encodeMont (modulusValue s) 1

private theorem input_readable {base : BitVec 64} {s : State} {p : BitVec 64}
    (input : (leftInput s).Contains p ∨ (publicInput s).Contains p ∨ (constants s).Contains p) :
    (scopeAt (powerBase base) s).protected p := by
  exact .inl (.inr (.inr input))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 18000 in
noncomputable def PowerReady.invocation {base : BitVec 64} {s : State} (h : PowerReady base s) :
    Invocation (powerBase base) where
  cpu := powerView base s
  pc := h.pc
  alive := h.alive
  code := code_view h.code (fun i hi => by
    apply Or.inl
    apply Or.inl
    change i < (Crypto.Secp256k1.ModPow.ARM64.imageAt (powerBase base) .exponentiate).code.length at hi
    rw [power_code_length] at hi
    exact caller_region_contains_offset _ h.validCode i hi)
  child := code_view h.child (fun i hi => by
    apply Or.inl
    apply Or.inr
    apply Or.inl
    change i < (Crypto.Secp256k1.ModPow.ARM64.imageAt (powerBase base) .multiply).code.length at hi
    rw [multiply_code_length] at hi
    exact caller_region_contains_offset _ h.validChild i hi)
  validCode := h.validCode
  validChild := h.validChild
  stackSize := h.stackSize
  stackAlignment := h.stackAlignment
  returnAlignment := h.returnAlignment
  baseAlignment := h.baseAlignment
  exponentAlignment := h.exponentAlignment
  tableAlignment := h.tableAlignment
  outputAlignment := h.outputAlignment
  baseValid := h.baseValid
  exponentValid := h.exponentValid
  tableValid := h.tableValid
  outputValid := h.outputValid
  stackBase := h.stackBase
  stackExponent := h.stackExponent
  stackTable := h.stackTable
  stackOutput := h.stackOutput
  stackCode := h.stackCode
  stackChild := h.stackChild
  outputBase := h.outputBase
  outputExponent := h.outputExponent
  outputTable := h.outputTable
  outputCode := h.outputCode
  outputChild := h.outputChild
  stackRead := fun p hit => restrict_byte_read (.inr (.inl hit)) (h.stackRead p hit)
  stackWrite := fun p hit => restrict_byte_write (.inl hit) (h.stackWrite p hit)
  baseRead := fun p hit => restrict_byte_read (input_readable (.inl hit)) (h.baseRead p hit)
  expRead := fun p hit => restrict_byte_read (input_readable (.inr (.inl hit))) (h.expRead p hit)
  tableRead := fun p hit => restrict_byte_read (input_readable (.inr (.inr hit))) (h.tableRead p hit)
  outputWrite := fun p hit => restrict_byte_write (.inr hit) (h.outputWrite p hit)
  modulo := by simpa only [modulusValue, inverseWord, powerView, Crypto.BlsFp12Mul.ARM64.view_reg,
    Crypto.BlsFp12Mul.ARM64.view_mem, readLimbs, wordAt, restricted_read64] using h.modulo
  baseReduced := by simpa only [originalBase, modulusValue, powerView, Crypto.Secp256k1.ModPow.ARM64.baseInput, Crypto.BlsFp12Mul.ARM64.view_reg,
    Crypto.BlsFp12Mul.ARM64.view_mem, readLimbs, wordAt, restricted_read64] using h.baseReduced
  tableOne := by simpa only [modulusValue, inverseWord, powerView, Crypto.BlsFp12Mul.ARM64.view_reg,
    Crypto.BlsFp12Mul.ARM64.view_mem, readLimbs, wordAt, restricted_read64] using h.tableOne
  permissions := view_scoped _ _

end Crypto.Secp256k1.PointAffine.ARM64
