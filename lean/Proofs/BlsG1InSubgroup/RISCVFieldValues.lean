import Proofs.BlsG1InSubgroup.RISCVFieldResources
import Proofs.BlsG1InSubgroup.EncodedComparison

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFp6Mul (fromFp toFp fromFp_toFp)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fp)
open scoped EthLib.Cryptography.Bls.Fp

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

attribute [local irreducible] Arm64.Memory.read64

def FieldValue (s : CPU) (addr : Addr) (value : Fp) : Prop := (readLimbs s.mem addr).value = fromFp value

theorem FieldValue.bound {s : CPU} {addr : Addr} {value : Fp} (h : FieldValue s addr value) :
    (readLimbs s.mem addr).value < modulus := by
  rw [show (readLimbs s.mem addr).value = fromFp value from h]
  exact value.lt

theorem read_limbs_preserved {before after : CPU} {addr : Addr}
    (keep : ∀ j < 48, after.mem.cells (addr + BitVec.ofNat 64 j) = before.mem.cells (addr + BitVec.ofNat 64 j)) :
    readLimbs after.mem addr = readLimbs before.mem addr := by
  have word (offset : Nat) (within : offset + 8 ≤ 48) :
      after.mem.read64 (addr + BitVec.ofNat 64 offset) = before.mem.read64 (addr + BitVec.ofNat 64 offset) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply keep
    have := j.isLt
    omega
  have first : after.mem.read64 addr = before.mem.read64 addr := by
    simpa only [BitVec.add_zero] using word 0 (by decide)
  unfold readLimbs
  have w1 : after.mem.read64 (addr + 8) = before.mem.read64 (addr + 8) := word 8 (by decide)
  have w2 : after.mem.read64 (addr + 16) = before.mem.read64 (addr + 16) := word 16 (by decide)
  have w3 : after.mem.read64 (addr + 24) = before.mem.read64 (addr + 24) := word 24 (by decide)
  have w4 : after.mem.read64 (addr + 32) = before.mem.read64 (addr + 32) := word 32 (by decide)
  have w5 : after.mem.read64 (addr + 40) = before.mem.read64 (addr + 40) := word 40 (by decide)
  rw [first,w1,w2,w3,w4,w5]

theorem FieldValue.preserved {before after : CPU} {addr : Addr} {value : Fp}
    (h : FieldValue before addr value)
    (keep : ∀ j < 48, after.mem.cells (addr + BitVec.ofNat 64 j) = before.mem.cells (addr + BitVec.ofNat 64 j)) :
    FieldValue after addr value := by
  unfold FieldValue at h ⊢
  rwa [read_limbs_preserved keep]

private theorem toFp_from (x : Fp) : toFp (fromFp x) = x := by
  have injective : Function.Injective fromFp := by
    intro a b same
    cases a with
    | mk a ha =>
      cases b with
      | mk b hb =>
        have eq : a = b := EthLib.Cryptography.Montgomery.Limbs.val_injective same
        cases eq
        rfl
  apply injective
  rw [fromFp_toFp]
  exact Nat.mod_eq_of_lt x.lt

structure FieldReturn (i : Fin 10) (base : Addr) (s out : CPU) : Prop where
  pc : out.pc = base + BitVec.ofNat 64 (fieldCallOffset i + 4)
  status : out.reg 10#5 = 0#64
  retained : ∀ r ∈ wrapperRetained, out.reg r = s.reg r

private theorem retained_registers (r : Reg) (kept : r ∈ wrapperRetained) :
    r ≠ 1#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 := by
  have h : ∀ r : Reg, r ∈ wrapperRetained → r ≠ 1#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 := by decide +kernel
  exact h r kept

namespace Product

open Crypto.BlsFpMul.RISCV64.StandardCall (Call CallResult encoded expected)

theorem field_of_result {base : Addr} {c : Call base} {out : CPU} {x y : Fp}
    (left : FieldValue c.cpu (c.cpu.reg 10#5) x) (right : FieldValue c.cpu (c.cpu.reg 11#5) y)
    (result : CallResult c out) : FieldValue out (c.cpu.reg 12#5) (x * y) := by
  have value := congrArg ofLE result.output
  change ofLE (toLE 48 (readLimbs out.mem (c.cpu.reg 12#5)).value) =
    ofLE (Crypto.BlsFpMul.ethlibBytes
      (toLE 48 (readLimbs c.cpu.mem (c.cpu.reg 10#5)).value)
      (toLE 48 (readLimbs c.cpu.mem (c.cpu.reg 11#5)).value)) at value
  have decoded (w : Crypto.BlsFpNeg.Words) : ofLE (toLE 48 w.value) = w.value := by
    rw [EthLib.Base.ByteOrder.ofLE_toLE]
    exact Nat.mod_eq_of_lt (show w.value < 256 ^ 48 from w.value_lt)
  rw [decoded,Crypto.BlsFpMul.ethlibBytes,decoded,decoded] at value
  unfold FieldValue at left right ⊢
  rw [left,right,toFp_from,toFp_from,EthLib.Base.ByteOrder.ofLE_toLE,
    Nat.mod_eq_of_lt (show fromFp (x * y) < 256 ^ 48 from Nat.lt_trans (x * y).lt (by decide))] at value
  exact value

theorem returns {base childBase : Addr} {i : Fin 10} {s out : CPU} {c : Call childBase}
    (pc : s.pc = base + (fieldSite i).offset)
    (cpu : c.cpu = runDecoded (fieldLaunch i) s) (result : CallResult c out) :
    FieldReturn i base s out := by
  have enter := field_entry i base s pc
  refine ⟨result.pc.trans (cpu ▸ enter.link),result.status,?_⟩
  intro r kept
  have exclusions := retained_registers r kept
  have before : c.cpu.reg r = s.reg r := by
    rw [cpu]
    exact field_launch_preserves i s r exclusions.1 exclusions.2.1 exclusions.2.2.1 exclusions.2.2.2
  have saved : ∀ r : Reg, r ∈ wrapperRetained →
      r = 2#5 ∨ r ∈ Crypto.BlsFpMul.RISCV64.StandardCall.stableRegisters ++ Crypto.Kzg.FrMul.RISCV64.saveRegs := by
    decide +kernel
  rcases saved r kept with equal | inSaved
  · subst r
    exact result.stack.trans before
  · exact (result.saved r inSaved).trans before

end Product

namespace Sum

open Crypto.BlsFpAdd.RISCV64.Standard (Call Result)

theorem field_of_result {base : Addr} {c : Call base} {out : CPU} {x y : Fp}
    (left : FieldValue c.cpu (c.cpu.reg 10#5) x) (right : FieldValue c.cpu (c.cpu.reg 11#5) y)
    (result : Result c out) : FieldValue out (c.cpu.reg 12#5) (x + y) := by
  have value := result.fieldValue
  change (readLimbs out.mem (c.cpu.reg 12#5)).value = Crypto.BlsFpAdd.ethlibReference
    (readLimbs c.cpu.mem (c.cpu.reg 10#5)).bytes (readLimbs c.cpu.mem (c.cpu.reg 11#5)).bytes at value
  unfold FieldValue at left right ⊢
  rw [Crypto.BlsFpAdd.ethlibReference,Crypto.BlsFpNeg.ofLE_words,Crypto.BlsFpNeg.ofLE_words,left,right,toFp_from,toFp_from] at value
  exact value

theorem returns {base childBase : Addr} {i : Fin 10} {s out : CPU} {c : Call childBase}
    (pc : s.pc = base + (fieldSite i).offset)
    (cpu : c.cpu = runDecoded (fieldLaunch i) s) (result : Result c out) :
    FieldReturn i base s out := by
  have enter := field_entry i base s pc
  refine ⟨result.returns.trans (cpu ▸ enter.link),result.status,?_⟩
  intro r kept
  have exclusions := retained_registers r kept
  have before : c.cpu.reg r = s.reg r := by
    rw [cpu]
    exact field_launch_preserves i s r exclusions.1 exclusions.2.1 exclusions.2.2.1 exclusions.2.2.2
  apply Eq.trans (result.saved r ?_) before
  revert kept
  have h : ∀ r : Reg, r ∈ wrapperRetained → r ∉ ([5,6,7,10,11,12,13,14,15,16,17,28,29,30,31] : List Reg) := by decide +kernel
  exact h r

end Sum

#print axioms FieldValue.preserved
#print axioms Product.field_of_result
#print axioms Sum.field_of_result
#print axioms Product.returns
#print axioms Sum.returns

end Crypto.BlsG1InSubgroup.RISCV64
