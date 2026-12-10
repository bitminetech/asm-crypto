import Proofs.BlsFpFromBytes.RISCVStandardPrepared
import Proofs.BlsFpMul.RISCVStandardFrame

namespace Crypto.BlsFpFromBytes.StandardRISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.BlsFpNeg (Words modulus modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.BlsFpCanonical.RISCV64 (frameBase frameMemory)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (Inputs SerialResult)
open Crypto.Kzg.FrMul.RISCV64 (savedMemory save_outside)
open Crypto.Poly1305.RISCV64 (align_link)
open EthLib.Base.ByteOrder (toLE toLE_ofLE)

theorem CallReady.outside {base : Addr} {c : Invocation base} (ready : CallReady c) (p : Addr)
    (outside : ¬(stackRegion c.cpu).Contains p) : (called c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have away : ¬(localRegion c.cpu).Contains p := fun inside => outside (c.local_region.2 p inside)
  have past : 160 ≤ (p - frameBase c.cpu).toNat := caller_outside_delta _ c.local_region.1 _ away
  rw [ready.memory, writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 48 ≤ 160) past)]
  exact frame_keeps c p outside

theorem CallReady.literal_words {base : Addr} {c : Invocation base} (r : CallReady c) :
    readLimbs (called c.cpu).mem (frameBase c.cpu) =
      reverseWords (readLimbs c.cpu.mem (c.cpu.reg 10#5)) := by
  rw [r.memory]
  let value := reverseWords (readLimbs c.cpu.mem (c.cpu.reg 10#5))
  have read (i : Fin 6) :=
    writeWords_word (frameMemory c.cpu) (frameBase c.cpu) (nthWord value) 6 i.val i.isLt (by decide)
  have zero := read 0
  have one := read 1
  have two := read 2
  have three := read 3
  have four := read 4
  have five := read 5
  simp [nthWord] at zero one two three four five
  change readLimbs (writeWords (frameMemory c.cpu) (frameBase c.cpu) (nthWord value) 6) (frameBase c.cpu) = value
  unfold readLimbs
  rw [zero, one, two, three, four, five]

theorem CallReady.nested_stack {base : Addr} {c : Invocation base} (r : CallReady c) :
    Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu) = ⟨(stackRegion c.cpu).base, 80⟩ := by
  change (⟨(called c.cpu).reg 2#5 - 80#64, 80⟩ : Region) = _
  rw [r.sp, frameBase, BitVec.sub_sub]
  rfl

theorem Invocation.nested_region {base : Addr} (c : Invocation base) (ready : CallReady c) :
    let r := Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)
    r.Valid ∧ (∀ p, r.Contains p → (stackRegion c.cpu).Contains p) := by
  dsimp only
  rw [ready.nested_stack]
  have bounds := c.stackValid
  change (stackRegion c.cpu).base.toNat + 240 ≤ 2 ^ 64 at bounds
  constructor
  · change (stackRegion c.cpu).base.toNat + 80 ≤ 2 ^ 64
    omega
  · intro p hp
    change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 80 at hp
    change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 240
    omega

attribute [local irreducible] called savedMemory

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem read_outside {base : Addr} {c : Invocation base} (ready : CallReady c) (r : Region)
    (region : r.Valid) (disjoint : (stackRegion c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (savedMemory (called c.cpu)).read64 (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  have inOther : r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset r region _ (by have := i.isLt; omega)
  have skip : ¬(stackRegion c.cpu).Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) :=
    fun witnessed => disjoint _ ⟨witnessed, inOther⟩
  have noChild : ¬(Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Contains
      (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) := fun inside => skip ((c.nested_region ready).2 _ inside)
  exact (save_outside _ (c.nested_region ready).1 _ noChild).trans
    (ready.outside _ skip)

theorem CallReady.preserved_limbs {base : Addr} {c : Invocation base} (ready : CallReady c) (r : Region) (extent : 48 ≤ r.bytes)
    (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) :
    readLimbs (savedMemory (called c.cpu)) r.base = readLimbs c.cpu.mem r.base := by
  have low := read_outside ready r valid apart 0 (by omega)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, read_outside ready r valid apart 8 (by omega), read_outside ready r valid apart 16 (by omega),
    read_outside ready r valid apart 24 (by omega),
    read_outside ready r valid apart 32 (by omega), read_outside ready r valid apart 40 (by omega)]

theorem literal_region {base : Addr} (c : Invocation base) (ready : CallReady c) :
    (⟨frameBase c.cpu, 48⟩ : Region).Valid ∧
      (Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Disjoint ⟨frameBase c.cpu, 48⟩ := by
  rw [ready.nested_stack]
  have room := c.stackRoom
  have limit := (c.cpu.reg 2#5).isLt
  have localAddress : (frameBase c.cpu).toNat = (c.cpu.reg 2#5).toNat - 160 := stack_sub 160 (by omega)
  have outerAddress : (stackRegion c.cpu).base.toNat = (c.cpu.reg 2#5).toNat - 240 := stack_sub 240 room
  constructor
  · change (frameBase c.cpu).toNat + 48 ≤ _
    omega
  · intro p hit
    change ((stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 80) ∧
      ((frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 48) at hit
    omega

private theorem constant_spot {base : Addr} {c : Invocation base} (ready : CallReady c) :
    Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress (called c.cpu) = (constantRegion base).base := by
  unfold Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress
  rw [ready.pc]
  rfl

theorem CallReady.multiply_inputs {base : Addr} {c : Invocation base} (ready : CallReady c) : Inputs (called c.cpu) := by
  have constantApart : (stackRegion c.cpu).Disjoint (constantRegion base) :=
    fun p ⟨outer, pool⟩ => c.scopeSeparated p (.inr (.inl pool)) (.inr outer)
  refine ⟨?_, ?_, ?_⟩
  · rw [constant_spot ready]
    exact (ready.preserved_limbs _ (by change 48 ≤ 56; decide) c.constantValid constantApart).trans c.constants
  · rw [constant_spot ready]
    exact (read_outside ready _ c.constantValid constantApart 48 (by change 56 ≤ 56; decide)).trans c.inverse
  · change (readLimbs (savedMemory (called c.cpu)) ((called c.cpu).reg 11#5)).value < modulus
    rw [ready.right]
    rw [ready.preserved_limbs _ (by change 48 ≤ 48; decide) c.radixValid c.stackRadix, c.radix]
    exact radixSquared_valid


def multiplied (s : CPU) := execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (called s)

theorem CallReady.native_mul {base : Addr} {c : Invocation base} (ready : CallReady c) :
    ∃ output : Words, SerialResult (called c.cpu) (multiplied c.cpu) output :=
  Crypto.BlsFpMul.RISCV64.StandardCall.serial_effect _ ready.multiply_inputs

theorem CallReady.mul_pc {base : Addr} {c : Invocation base} (ready : CallReady c) (w : Words)
    (h : SerialResult (called c.cpu) (multiplied c.cpu) w) :
    (multiplied c.cpu).pc = continueAt base := by
  have pc : (multiplied c.cpu).pc = (called c.cpu).reg 1#5 &&& ~~~(1 : Addr) := h.pc
  rw [pc, ready.link]
  apply align_link
  unfold continueAt
  rw [BitVec.toNat_add]
  have even := c.codeAlign
  change (base.toNat + 632) % (2^64) % 2 = 0
  omega

theorem CallReady.serial_value {base : Addr} {c : Invocation base} (ready : CallReady c) (out : Words)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) out) :
    out.bytes = toLE 48 (Crypto.BlsFpMul.referenceValue
      (inputValue (readLimbs c.cpu.mem (inputRegion c.cpu).base).bytes) radixSquared) := by
  have preserved := ready.preserved_limbs (radixRegion base) (Nat.le_refl 48) c.radixValid c.stackRadix
  have left : (called c.cpu).reg 10 = frameBase c.cpu := ready.left
  have right : (called c.cpu).reg 11 = (radixRegion base).base := ready.right
  have operand : readLimbs (savedMemory (called c.cpu)) (frameBase c.cpu) =
      reverseWords (readLimbs c.cpu.mem (c.cpu.reg 10#5)) := by
    have slots := literal_region c ready
    have keep := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside _ (c.nested_region ready).1
      (⟨frameBase c.cpu,48⟩ : Region) slots.1 slots.2 (Nat.le_refl 48)
    exact keep.trans ready.literal_words
  have result := returned.refer
  rw [left, right, preserved, operand, c.radix] at result
  have encoded : out.bytes = toLE 48 out.value := by rw [← ofLE_words, toLE_ofLE]
  rw [encoded, result, input_words_value]
  rfl

end Crypto.BlsFpFromBytes.StandardRISCV64
