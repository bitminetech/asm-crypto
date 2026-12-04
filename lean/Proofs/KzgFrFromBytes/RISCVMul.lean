import Proofs.KzgFrFromBytes.RISCVReject

namespace Crypto.Kzg.FrFromBytes.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul.RISCV64 (Inputs savedMemory savedStack save_outside)

open Crypto.Kzg.FrFromDigest (digestWords digestAt digest_words_value reference_mul referenceBytes radix_squared_canonical)
open Crypto.Kzg.FrFromDigest.RISCV64 (frameBase frameMemory inputWord)
open Crypto.Kzg.FrMul.RISCV64 (SerialResult)
open Crypto.Poly1305.RISCV64 (align_link)
open EthLib.Base.ByteOrder (toLE)

theorem CallReady.outside {base : Addr} {c : Invocation base} (ready : CallReady c) (p : Addr)
    (outside : ¬(stackRegion c.cpu).Contains p) : (called c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have away : ¬(localRegion c.cpu).Contains p := fun inside => outside (c.local_region.2 p inside)
  have past : 144 ≤ (p - frameBase c.cpu).toNat := caller_outside_delta _ c.local_region.1 _ away
  rw [ready.memory, writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 32 ≤ 144) past)]
  exact frame_keeps c p outside

theorem CallReady.literal_words {base : Addr} {c : Invocation base} (r : CallReady c) :
    readLimbs (called c.cpu).mem (frameBase c.cpu) = digestWords c.cpu.mem (c.cpu.reg 11#5) := by
  rw [r.memory]
  have read (i : Fin 4) := writeWords_word (frameMemory c.cpu) (frameBase c.cpu) (inputWord (digestWords c.cpu.mem (c.cpu.reg 11#5))) 4 i.val i.isLt (by decide)
  have zero := read 0
  have one := read 1
  have two := read 2
  have three := read 3
  simp only [inputWord, Fin.val_zero, Fin.val_one, Nat.mul_zero, BitVec.add_zero] at zero one two three
  change (frameMemory c.cpu |> fun m => writeWords m (frameBase c.cpu) (inputWord (digestWords c.cpu.mem (c.cpu.reg 11#5))) 4).read64
    (frameBase c.cpu + 16#64) = _ at two
  change (frameMemory c.cpu |> fun m => writeWords m (frameBase c.cpu) (inputWord (digestWords c.cpu.mem (c.cpu.reg 11#5))) 4).read64
    (frameBase c.cpu + 24#64) = _ at three
  unfold readLimbs
  rw [zero, one, two, three]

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
  change (stackRegion c.cpu).base.toNat + 224 ≤ 2 ^ 64 at bounds
  constructor
  · change (stackRegion c.cpu).base.toNat + 80 ≤ 2 ^ 64
    omega
  · intro p hp
    change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 80 at hp
    change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 224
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

theorem CallReady.preserved_limbs {base : Addr} {c : Invocation base} (ready : CallReady c) (r : Region) (extent : 32 ≤ r.bytes)
    (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) :
    readLimbs (savedMemory (called c.cpu)) r.base = readLimbs c.cpu.mem r.base := by
  have low := read_outside ready r valid apart 0 (by omega)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, read_outside ready r valid apart 8 (by omega), read_outside ready r valid apart 16 (by omega),
    read_outside ready r valid apart 24 (by omega)]

theorem literal_region {base : Addr} (c : Invocation base) (ready : CallReady c) :
    (⟨frameBase c.cpu, 32⟩ : Region).Valid ∧
      (Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Disjoint ⟨frameBase c.cpu, 32⟩ := by
  rw [ready.nested_stack]
  have room := c.stackRoom
  have limit := (c.cpu.reg 2#5).isLt
  have localAddress : (frameBase c.cpu).toNat = (c.cpu.reg 2#5).toNat - 144 := stack_sub 144 (by omega)
  have outerAddress : (stackRegion c.cpu).base.toNat = (c.cpu.reg 2#5).toNat - 224 := stack_sub 224 room
  constructor
  · change (frameBase c.cpu).toNat + 32 ≤ _
    omega
  · intro p hit
    change ((stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 80) ∧
      ((frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 32) at hit
    omega

private theorem constant_spot {base : Addr} {c : Invocation base} (ready : CallReady c) :
    Crypto.Kzg.FrMul.RISCV64.poolAddress (called c.cpu) = (constantRegion base).base := by
  unfold Crypto.Kzg.FrMul.RISCV64.poolAddress
  rw [ready.pc]
  rfl

theorem CallReady.multiply_inputs {base : Addr} {c : Invocation base} (ready : CallReady c) : Inputs (called c.cpu) := by
  have constantApart : (stackRegion c.cpu).Disjoint (constantRegion base) :=
    fun p ⟨outer, pool⟩ => c.scopeSeparated p (.inr (.inl pool)) (.inr outer)
  refine ⟨?_, ?_, ?_⟩
  · rw [constant_spot ready]
    exact (ready.preserved_limbs _ (by change 32 ≤ 40; decide) c.constantValid constantApart).trans c.constants
  · rw [constant_spot ready]
    exact (read_outside ready _ c.constantValid constantApart 32 (by change 40 ≤ 40; decide)).trans c.inverse
  · change (readLimbs (savedMemory (called c.cpu)) ((called c.cpu).reg 12#5)).value < modulus
    rw [ready.right]
    rw [ready.preserved_limbs _ (by change 32 ≤ 32; decide) c.radixValid c.stackRadix, c.radix]
    exact radix_squared_canonical


def multiplied (s : CPU) := execute Crypto.Kzg.FrMul.RISCV64.program (called s)

theorem CallReady.native_mul {base : Addr} {c : Invocation base} (ready : CallReady c) :
    ∃ output : Words, SerialResult (called c.cpu) (multiplied c.cpu) output :=
  Crypto.Kzg.FrMul.RISCV64.serial_effect _ ready.multiply_inputs

theorem CallReady.mul_pc {base : Addr} {c : Invocation base} (ready : CallReady c) (w : Words)
    (h : SerialResult (called c.cpu) (multiplied c.cpu) w) :
    (multiplied c.cpu).pc = continueAt base := by
  have pc : (multiplied c.cpu).pc = (called c.cpu).reg 1#5 &&& ~~~(1 : Addr) := h.pc
  rw [pc, ready.link]
  apply align_link
  unfold continueAt
  rw [BitVec.toNat_add]
  have even := c.codeAlign
  change (base.toNat + 440) % (2^64) % 2 = 0
  omega

theorem CallReady.serial_value {base : Addr} {c : Invocation base} (ready : CallReady c) (out : Words)
    (returned : SerialResult (called c.cpu) (multiplied c.cpu) out) :
    toLE 32 out.value = referenceBytes (digestAt c.cpu.mem (c.cpu.reg 11#5)) := by
  have preserved := ready.preserved_limbs (radixRegion base) (by change 32 ≤ 32; decide) c.radixValid c.stackRadix
  have left : (called c.cpu).reg 11 = frameBase c.cpu := ready.left
  have right : (called c.cpu).reg 12 = (radixRegion base).base := ready.right
  have operand : readLimbs (savedMemory (called c.cpu)) (frameBase c.cpu) = digestWords c.cpu.mem (c.cpu.reg 11#5) := by
    have slots := literal_region c ready
    have keep := Crypto.Kzg.FrMul.RISCV64.load_limbs_outside _ (c.nested_region ready).1
      (⟨frameBase c.cpu,32⟩ : Region) slots.1 slots.2 (by change 32 ≤ 32; decide)
    exact keep.trans ready.literal_words
  have result := returned.refer
  rw [left, right, preserved, operand, c.radix, digest_words_value] at result
  exact congrArg (toLE 32) (result.trans (reference_mul _))

end Crypto.Kzg.FrFromBytes.RISCV64
