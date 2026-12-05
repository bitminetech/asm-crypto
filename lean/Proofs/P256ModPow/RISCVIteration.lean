import Proofs.P256ModPow.RISCVProductProgress

namespace Crypto.P256.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def bitTaken (s : CPU) : Bool :=
  let counter := (s.reg 20).toNat
  (s.mem.read64 (s.reg 18 + BitVec.ofNat 64 (8 * (counter / 64)))).getLsbD (counter % 64)

theorem bit_taken_eq (s : CPU) (i : Fin 256) (counter : s.reg 20 = BitVec.ofNat 64 i.val) :
    bitTaken s = (exponentValue s).testBit i.val := by
  have fits : i.val < 2 ^ 64 := by have := i.isLt; omega
  have limb : s.mem.read64 (s.reg 18 + BitVec.ofNat 64 (8 * (i.val / 64))) =
      limbAt (readLimbs s.mem (s.reg 18)) (i.val / 64) := by
    have bound : i.val / 64 ≤ 3 := by have := i.isLt; omega
    interval_cases k : i.val / 64 <;> simp [readLimbs, limbAt, k]
  rw [bitTaken, counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, limb]
  exact exponent_bit _ i

def products (s : CPU) : CPU :=
  let square := ProductSite.square.out s
  let tested := gate square
  if bitTaken square then ProductSite.multiply.out tested else tested

def cycle (s : CPU) : CPU := run latch (products s)

structure Products (s t : CPU) : Prop where
  pc : t.pc = s.pc + 48#64
  pointers : Pointers s t
  counter : t.reg 20 = s.reg 20
  ready : RoundReady t
  base : multiplicand t = multiplicand s
  table : modulus t = modulus s
  exponent : exponentValue t = exponentValue s
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → t.mem.cells p = s.mem.cells p

theorem ProductSite.aligned_return {base : Addr} {s : CPU} (aligned : base.toNat % 2 = 0) (site : ProductSite)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) : (s.pc + 12#64).toNat % 2 = 0 := by
  rw [pc, BitVec.add_assoc]
  have offset : (BitVec.ofNat 64 site.offset + 12#64).toNat % 2 = 0 := by cases site <;> decide +kernel
  rw [BitVec.toNat_add]
  omega

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 17000 in
theorem products_effect {base : Addr} (aligned : base.toNat % 2 = 0) (s : CPU) (i : Fin 256)
    (pc : s.pc = base + 86#64) (counter : s.reg 20 = BitVec.ofNat 64 i.val)
    (ready : RoundReady s) : Products s (products s) ∧
      accumulator (products s) = round (modulus s) (multiplicand s) (exponentValue s) i.val (accumulator s) := by
  let square := ProductSite.square.out s
  let checked := gate square
  have power := ProductSite.square.product_effect pc ready (ProductSite.square.aligned_return aligned pc)
  have squareReady := power.next_ready ready
  have squareSame := power.stable ready.geometry
  have index : square.reg 20 = BitVec.ofNat 64 i.val := power.counter.trans counter
  obtain ⟨branch, bytes, stay⟩ := gate_effect square i index
  have keep : Pointers square checked := ⟨stay _ (by decide), stay _ (by decide), stay _ (by decide), stay _ (by decide)⟩
  have roles := power.pointers.trans keep
  have equivalence := keep.unchanged bytes
  have evaluated := keep.ready bytes squareReady
  have bit : bitTaken square = (exponentValue s).testBit i.val := by
    rw [bit_taken_eq square i index, squareSame.exponent]
  have tested : bitTaken square = (square.mem.read64 (exponentAddress square i)).getLsbD (i.val % 64) := by
    have fits : i.val < 2 ^ 64 := by have := i.isLt; omega
    rw [bitTaken, index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, exponentAddress]
  have branchPC : checked.pc = if bitTaken square then square.pc + 24#64 else square.pc + 36#64 := by
    rw [tested]
    exact branch
  have acc : accumulator checked = Crypto.P256.ModMul.referenceValue (modulus s) (accumulator s) (accumulator s) := by
    change (readLimbs checked.mem (resultSlot checked).base).value = _
    rw [bytes, keep.result_slot]
    exact power.value
  have retained (p : Addr) (stack : ¬(nestedStack s).Contains p) (out : ¬(resultSlot s).Contains p) :
      checked.mem.cells p = s.mem.cells p := by
    rw [show checked.mem = _ from bytes]
    exact power.frame p stack out
  change Products s (if bitTaken square then ProductSite.multiply.out checked else checked) ∧
    accumulator (if bitTaken square then ProductSite.multiply.out checked else checked) = _
  rw [round, ← bit]
  cases take : bitTaken square
  · simp only [take, Bool.false_eq_true, if_false] at branchPC ⊢
    have location : checked.pc = s.pc + 48#64 := by
      rw [branchPC, show square.pc = _ from power.pc, BitVec.add_assoc]
      rfl
    refine ⟨⟨location, roles, (stay 20 (by decide)).trans power.counter, evaluated,
      equivalence.base.trans squareSame.base, equivalence.modulus.trans squareSame.modulus,
      equivalence.exponent.trans squareSame.exponent, retained⟩, ?_⟩
    exact acc
  · simp only [take, if_true] at branchPC ⊢
    have location : checked.pc = base + BitVec.ofNat 64 ProductSite.multiply.offset := by
      rw [branchPC, show square.pc = _ from power.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have mul := ProductSite.multiply.product_effect location evaluated
      (ProductSite.multiply.aligned_return aligned location)
    have same := mul.stable evaluated.geometry
    refine ⟨⟨?_, roles.trans mul.pointers, mul.counter.trans ((stay 20 (by decide)).trans power.counter),
      mul.next_ready evaluated, same.base.trans (equivalence.base.trans squareSame.base),
      same.modulus.trans (equivalence.modulus.trans squareSame.modulus),
      same.exponent.trans (equivalence.exponent.trans squareSame.exponent), ?_⟩, ?_⟩
    · rw [mul.pc, branchPC, show square.pc = _ from power.pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · intro p stack out
      have save : nestedStack checked = nestedStack s := by rw [nestedStack, nestedStack, roles.work_area]
      exact (mul.frame p (by rwa [save]) (by rwa [roles.result_slot])).trans (retained p stack out)
    · have baseWord : (readLimbs checked.mem (ProductSite.multiply.operandSlot checked).base).value = multiplicand s :=
        equivalence.base.trans squareSame.base
      rw [mul.value, equivalence.modulus, squareSame.modulus, acc, baseWord]

end Crypto.P256.ModPow.RISCV64
