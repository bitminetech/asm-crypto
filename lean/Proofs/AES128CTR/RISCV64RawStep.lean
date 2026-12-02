import Proofs.AES128CTR.RISCV64ExpandPrepareWord

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported (read32_write32 write32_cells_outside bv_add_sub_add_left region_store_delta)

def appendExpandWord (s : CPU) : CPU := runDecoded expandStoreWord s
def executeExpandWord (s : CPU) (n : Fin 40) : CPU := runDecoded expandWordLatch (appendExpandWord (prepareExpandWord s n))

structure OutsideRawExpansion (s : CPU) (p : BitVec 64) : Prop where
  temporary : OutsideSubWord s p
  words : 176 ≤ (p - s.reg 2#5).toNat

private theorem raw_byte_outside_subword (s : CPU) (i : Fin 44) (j : Fin 4) :
    OutsideSubWord s (rawWordAddress s i.val + BitVec.ofNat 64 j.val) := by
  have fits : 4 * i.val + j.val < 176 := by have := i.isLt; have := j.isLt; omega
  have offset : (BitVec.ofNat 64 (4 * i.val + j.val)).toNat = 4 * i.val + j.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · unfold rawWordAddress subWordBuffer
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub, offset]
    change 64 ≤ ((2 ^ 64 - 176) + (4 * i.val + j.val)) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold rawWordAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.sub_eq_add_neg (s.reg 2#5) 320#64, bv_add_sub_add_left,
      BitVec.sub_eq_add_neg, BitVec.neg_neg, ← show BitVec.ofNat 64 320 = 320#64 from rfl, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem raw_words_separate (s : CPU) (i : Fin 44) (n : Fin 40) (j : Fin 4) (apart : i.val ≠ n.val + 4) :
    4 ≤ (rawWordAddress s i.val + BitVec.ofNat 64 j.val - rawWordAddress s (n.val + 4)).toNat := by
  have width := j.isLt
  have hi := i.isLt
  have hn := n.isLt
  unfold rawWordAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i.val + j.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * (n.val + 4) < 2 ^ 64)]
  by_cases higher : n.val + 4 < i.val
  · have reduction : 2 ^ 64 - 4 * (n.val + 4) + (4 * i.val + j.val) =
      2 ^ 64 + (4 * i.val + j.val - 4 * (n.val + 4)) := by omega
    rw [reduction, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

structure ExpandWordProgress (base : BitVec 64) (s out : CPU) (n : Fin 40) : Prop where
  value : rawWord out (n.val + 4) = scheduleWord (n.val + 4) (rawWord s (n.val + 3)) (rawWord s n.val)
    (UInt8.ofBitVec (s.mem.read8 (s.reg 20#5)))
  previous : ∀ i : Fin 44, i.val ≠ n.val + 4 → rawWord out i.val = rawWord s i.val
  cursor : out.reg 19#5 = BitVec.ofNat 64 (n.val + 5)
  schedule : out.reg 18#5 = s.reg 18#5
  roundConstant : out.reg 20#5 = s.reg 20#5 + (if n.val % 4 = 0 then 1#64 else 0#64)
  stack : out.reg 2#5 = s.reg 2#5
  pc : out.pc = expandPC base (if n.val + 1 < 40 then 0x36 else 0xac)
  frame : ∀ p, OutsideRawExpansion s p → out.mem.cells p = s.mem.cells p

attribute [local irreducible] prepareExpandWord runDecoded

set_option maxRecDepth 8192 in
theorem expand_word_effect (base : BitVec 64) (s : CPU) (n : Fin 40) (pc : s.pc = expandPC base 0x36)
    (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 4)) (aligned : base.toNat % 2 = 0)
    (access : ExpandWordAccess s n) : ExpandWordProgress base s (executeExpandWord s n) n := by
  let ready := prepareExpandWord s n
  let written := appendExpandWord ready
  let out := executeExpandWord s n
  obtain ⟨prep, atStore⟩ := prepare_expand_word_effect base s n pc index aligned access
  have words (i : Fin 44) : rawWord ready i.val = rawWord s i.val :=
    raw_read_stable s ready i.val prep.stack (fun j => prep.frame _ (raw_byte_outside_subword s i j))
  have address (i : Nat) : rawWordAddress ready i = rawWordAddress s i := by rw [rawWordAddress, rawWordAddress, prep.stack]
  obtain ⟨_, back, dst⟩ := expand_word_addresses ready n (prep.index.trans index)
  obtain ⟨mem, _, nextPC, regs⟩ := expand_store_word_effect ready
  have atLatch : written.pc = expandPC base 0xa2 := by
    rw [show written.pc = _ from nextPC, atStore]
    exact expand_pc_plus base 0x90 18
  have count : written.reg 19#5 = BitVec.ofNat 64 (n.val + 4) :=
    (regs _ (by decide) (by decide) (by decide)).trans (prep.index.trans index)
  obtain ⟨next, output, kept, cursor⟩ := expand_word_latch_effect base written n atLatch count
  have preserved (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 21#5) (d : r ≠ 19#5) : out.reg r = ready.reg r :=
    (kept r b d).trans (regs r a b c)
  have stack : out.reg 2#5 = s.reg 2#5 := (preserved _ (by decide) (by decide) (by decide) (by decide)).trans prep.stack
  let value := (ready.reg 21#5).setWidth 32 ^^^ rawWord ready n.val
  have stored : out.mem = ready.mem.write32 (rawWordAddress s (n.val + 4)) value := by
    rw [show out.mem = written.mem from output, show written.mem = _ from mem, dst, address, expandedWord, back]
    simp [BitVec.setWidth_xor, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
    rfl
  refine ⟨?_, ?_, next, (preserved _ (by decide) (by decide) (by decide) (by decide)).trans prep.schedule,
    (preserved _ (by decide) (by decide) (by decide) (by decide)).trans prep.roundConstant, stack, cursor, ?_⟩
  · have target : rawWordAddress out (n.val + 4) = rawWordAddress s (n.val + 4) := by
      unfold rawWordAddress
      rw [stack]
    rw [rawWord, target, stored, read32_write32]
    have backward : rawWord ready n.val = rawWord s n.val := words ⟨n.val, by have := n.isLt; omega⟩
    unfold value
    rw [prep.value, backward]
    by_cases rotates : n.val % 4 = 0
    · have transformed : (n.val + 4) % 4 = 0 := by omega
      simp only [scheduleWord, if_pos rotates, if_pos transformed]
      ac_rfl
    · have ordinary : ¬ (n.val + 4) % 4 = 0 := by omega
      simp only [scheduleWord, if_neg rotates, if_neg ordinary]
      ac_rfl
  · intro i apart
    apply raw_read_stable s out i.val stack
    intro j
    rw [stored]
    exact (write32_cells_outside _ _ _ _ (raw_words_separate s i n j apart)).trans
      (prep.frame _ (raw_byte_outside_subword s i j))
  · intro p away
    have fits : 4 * (n.val + 4) + 4 ≤ 176 := by have := n.isLt; omega
    have geometry : 4 ≤ (p - rawWordAddress s (n.val + 4)).toNat := region_store_delta _ _ _ _ _ fits away.words
    rw [stored]
    exact (write32_cells_outside _ _ _ _ geometry).trans (prep.frame p away.temporary)

end Crypto.AES128CTR.RISCV64
