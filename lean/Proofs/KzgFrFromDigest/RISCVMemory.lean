import Proofs.KzgFrFromDigest.RISCVPrefix

namespace Crypto.Kzg.FrFromDigest.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul.RISCV64 (Inputs savedMemory savedStack save_outside)

private theorem fold_words (m : Arm64.Memory) (base : Addr) (src : Nat → Addr) (n : Nat) :
    (List.range n).foldl (fun mem i => mem.write64 (base + BitVec.ofNat 64 (8 * i)) (src i)) m =
      writeWords m base src n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    rfl

theorem frame_words (s : CPU) :
    frameMemory s = writeWords s.mem (frameBase s + 32#64) (fun i => (reserve s).reg (saved[i]?.getD 0)) 13 := by
  have indexes : saved.zipIdx = (List.range 13).map (fun i => (saved[i]?.getD 0#5, i)) := by decide +kernel
  simp only [frameMemory]
  change saved.zipIdx.foldl (fun mem (r, i) =>
    mem.write64 ((reserve s).reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)) ((reserve s).reg r)) (reserve s).mem = _
  rw [indexes, List.foldl_map]
  have empty : (reserve s).mem = s.mem := rfl
  rw [empty, reserve_stack]
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact fold_words _ _ _ _

private theorem save_bound (s : CPU) (p : Addr) (past : 144 ≤ (p - frameBase s).toNat) :
    104 ≤ (p - (frameBase s + 32#64)).toNat := by
  rw [← BitVec.sub_sub, BitVec.toNat_sub]
  have width := (p - frameBase s).isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem Prepared.outside {s : CPU} {base : Addr} (r : Prepared s base) (p : Addr)
    (past : 144 ≤ (p - frameBase s).toNat) : (called s).mem.cells p = s.mem.cells p := by
  rw [r.memory, writeWords_outside _ _ _ _ _ (by omega), frame_words,
    writeWords_outside _ _ _ _ _ (save_bound s p past)]

theorem Prepared.literal_words {s : CPU} {base : Addr} (r : Prepared s base) :
    readLimbs (called s).mem (frameBase s) = digestWords (frameMemory s) (s.reg 11#5) := by
  rw [r.memory]
  have read (i : Fin 4) := writeWords_word (frameMemory s) (frameBase s) (inputWord (digestWords (frameMemory s) (s.reg 11#5))) 4 i.val i.isLt (by decide)
  have zero := read 0
  have one := read 1
  have two := read 2
  have three := read 3
  simp only [inputWord, Fin.val_zero, Fin.val_one, Nat.mul_zero, BitVec.add_zero] at zero one two three
  change (frameMemory s |> fun m => writeWords m (frameBase s) (inputWord (digestWords m (s.reg 11#5))) 4).read64
    (frameBase s + 16#64) = _ at two
  change (frameMemory s |> fun m => writeWords m (frameBase s) (inputWord (digestWords m (s.reg 11#5))) 4).read64
    (frameBase s + 24#64) = _ at three
  unfold readLimbs
  rw [zero, one, two, three]

theorem Prepared.nested_stack {s : CPU} {base : Addr} (r : Prepared s base) :
    Crypto.Kzg.FrMul.RISCV64.stackRegion (called s) = ⟨(stackRegion s).base, 80⟩ := by
  change (⟨(called s).reg 2#5 - 80#64, 80⟩ : Region) = _
  rw [r.sp, frameBase, BitVec.sub_sub]
  rfl

theorem Invocation.nested_region {base : Addr} (c : Invocation base) :
    let r := Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)
    r.Valid ∧ (∀ p, r.Contains p → (stackRegion c.cpu).Contains p) := by
  dsimp only
  rw [(prepared c).nested_stack]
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
private theorem read_outside {base : Addr} (c : Invocation base) (r : Region)
    (region : r.Valid) (disjoint : (stackRegion c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (savedMemory (called c.cpu)).read64 (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  let ready := prepared c
  apply read64_eq_of_cells
  intro i
  have inOther : r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset r region _ (by have := i.isLt; omega)
  have skip : ¬(stackRegion c.cpu).Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) :=
    fun witnessed => disjoint _ ⟨witnessed, inOther⟩
  have noChild : ¬(Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Contains
      (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) := fun inside => skip (c.nested_region.2 _ inside)
  have noOuter : ¬(localRegion c.cpu).Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) :=
    fun inside => skip (c.local_region.2 _ inside)
  exact (save_outside _ c.nested_region.1 _ noChild).trans
    (ready.outside _ (caller_outside_delta _ c.local_region.1 _ noOuter))

theorem Invocation.preserved_limbs {base : Addr} (c : Invocation base) (r : Region) (extent : 32 ≤ r.bytes)
    (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) :
    readLimbs (savedMemory (called c.cpu)) r.base = readLimbs c.cpu.mem r.base := by
  have low := read_outside c r valid apart 0 (by omega)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, read_outside c r valid apart 8 (by omega), read_outside c r valid apart 16 (by omega),
    read_outside c r valid apart 24 (by omega)]

theorem literal_region {base : Addr} (c : Invocation base) :
    (⟨frameBase c.cpu, 32⟩ : Region).Valid ∧
      (Crypto.Kzg.FrMul.RISCV64.stackRegion (called c.cpu)).Disjoint ⟨frameBase c.cpu, 32⟩ := by
  rw [(prepared c).nested_stack]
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

private theorem constant_spot {base : Addr} (c : Invocation base) :
    Crypto.Kzg.FrMul.RISCV64.poolAddress (called c.cpu) = (constantRegion base).base := by
  unfold Crypto.Kzg.FrMul.RISCV64.poolAddress
  rw [(prepared c).pc]
  rfl

theorem Invocation.multiply_inputs {base : Addr} (c : Invocation base) : Inputs (called c.cpu) := by
  have ready := prepared c
  have constantApart : (stackRegion c.cpu).Disjoint (constantRegion base) :=
    fun p ⟨outer, pool⟩ => c.scopeSeparated p (.inr (.inl pool)) (.inr outer)
  refine ⟨?_, ?_, ?_⟩
  · rw [constant_spot c]
    exact (c.preserved_limbs _ (by change 32 ≤ 40; decide) c.constantValid constantApart).trans c.constants
  · rw [constant_spot c]
    exact (read_outside c _ c.constantValid constantApart 32 (by change 40 ≤ 40; decide)).trans c.inverse
  · change (readLimbs (savedMemory (called c.cpu)) ((called c.cpu).reg 12#5)).value < modulus
    rw [ready.right]
    rw [c.preserved_limbs _ (by change 32 ≤ 32; decide) c.radixValid c.stackRadix, c.radix]
    exact radix_squared_canonical

private theorem original_word {base : Addr} (c : Invocation base) (off : Nat) (fits : off + 8 ≤ 32) :
    (frameMemory c.cpu).read64 ((inputRegion c.cpu).base + BitVec.ofNat 64 off) =
    c.cpu.mem.read64 ((inputRegion c.cpu).base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  let p := (inputRegion c.cpu).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val
  have input : (inputRegion c.cpu).Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.inputValid _ (by change off + i.val < 32; have := i.isLt; omega)
  have outside : ¬(localRegion c.cpu).Contains p :=
    fun h => c.stackInput p ⟨c.local_region.2 p h, input⟩
  have past := caller_outside_delta _ c.local_region.1 p outside
  rw [frame_words]
  exact writeWords_outside _ _ _ _ _ (save_bound _ _ past)

theorem digest_words_preserved {base : Addr} (c : Invocation base) :
    digestWords (frameMemory c.cpu) (c.cpu.reg 11#5) = digestWords c.cpu.mem (c.cpu.reg 11#5) := by
  have addr : (inputRegion c.cpu).base = c.cpu.reg 11#5 := rfl
  have low := original_word c 0 (by decide)
  simp only [BitVec.add_zero, addr] at low
  simp only [digestWords, ← reverse_load_word]
  rw [low, ← addr, original_word c 8 (by decide), original_word c 16 (by decide), original_word c 24 (by decide)]


end Crypto.Kzg.FrFromDigest.RISCV64
