import Proofs.AES128CTR.X86ExpandPrepareWord

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView_read byteView_read32 byteView_write32)
open Crypto.ARM64.Imported (read32_write32 read8_write32_outside bv_add_sub_add_left region_store_delta)

def appendExpandWord (s : Cpu) : Cpu := execute [expandXor, expandStore] s
def executeExpandWord (s : Cpu) (n : Fin 40) : Cpu := execute expandWordLatch (appendExpandWord (prepareExpandWord s n))

private theorem raw_byte_outside_subword (s : Cpu) (i : Fin 44) (j : Fin 4) :
    OutsideSubWord s (rawWordAddress s i.val + BitVec.ofNat 64 j.val) := by
  have fits : 4 * i.val + j.val < 176 := by have := i.isLt; have := j.isLt; omega
  have bit : (BitVec.ofNat 64 (4 * i.val + j.val)).toNat = 4 * i.val + j.val :=
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · unfold rawWordAddress subWordBuffer
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left, BitVec.toNat_sub, bit]
    change 64 ≤ ((2 ^ 64 - 176) + (4 * i.val + j.val)) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold rawWordAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.sub_eq_add_neg (s.regs.get .rsp) 360#64, bv_add_sub_add_left,
      BitVec.sub_eq_add_neg, BitVec.neg_neg, ← show BitVec.ofNat 64 360 = 360#64 from rfl, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem append_expansion_word_effect (s : Cpu) (n : Fin 40) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 4)) :
    let out := appendExpandWord s
    out.mem = s.mem.writeSize .d (rawWordAddress s (n.val + 4))
      ((s.regs.get .r14).setWidth 32 ^^^ rawWord s n.val |>.setWidth 64) ∧
    (∀ r, r ≠ .r14 → out.regs.get r = s.regs.get r) ∧ out.rip = s.rip + 9#64 ∧ out.ms = none := by
  obtain ⟨mem, regs, pc, active⟩ := expand_append_effect s live
  obtain ⟨_, back, target⟩ := expand_word_addresses s n index
  refine ⟨?_, regs, pc, active⟩
  change (execute [expandXor, expandStore] s).mem = _
  rw [mem, back, target]
  simp only [trunc_d_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
    BitVec.setWidth_xor, rawWord]

structure OutsideRawExpansion (s : Cpu) (p : Val) : Prop where
  temporary : OutsideSubWord s p
  words : 176 ≤ (p - s.regs.get .rsp).toNat

structure ExpandWordProgress (s out : Cpu) (n : Fin 40) : Prop where
  value : rawWord out (n.val + 4) =
    scheduleWord (n.val + 4) (rawWord s (n.val + 3)) (rawWord s n.val)
      (UInt8.ofBitVec (s.mem.read (s.regs.get .r13)))
  previous : ∀ i : Fin 44, i.val ≠ n.val + 4 → rawWord out i.val = rawWord s i.val
  cursor : out.regs.get .r12 = BitVec.ofNat 64 (n.val + 5)
  schedule : out.regs.get .rbp = s.regs.get .rbp
  roundConstant : out.regs.get .r13 = s.regs.get .r13 + (if rotateExpansionWord n then 1#64 else 0#64)
  stack : out.regs.get .rsp = s.regs.get .rsp
  status : out.ms = none
  frame : ∀ p, OutsideRawExpansion s p → out.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem expand_word_effect (base : Val) (s : Cpu) (n : Fin 40) (live : s.ms = none)
    (pc : s.rip = expandPC base 0x34) (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 4))
    (access : ExpandWordAccess base s n) :
    let out := executeExpandWord s n
    ExpandWordProgress s out n ∧ out.rip = expandPC base (if n.val + 1 < 40 then 0x34 else 0x110) := by
  let ready := prepareExpandWord s n
  let written := appendExpandWord ready
  let out := executeExpandWord s n
  obtain ⟨prep, before⟩ := prepare_expand_word_effect base s n live pc index access
  have words (i : Fin 44) : rawWord ready i.val = rawWord s i.val :=
    raw_read_stable s ready _ prep.stack (fun j => prep.frame _ (raw_byte_outside_subword s i j))
  have address (i : Nat) : rawWordAddress ready i = rawWordAddress s i := by unfold rawWordAddress; rw [prep.stack]
  obtain ⟨stored, regs, appendedPC, active⟩ := append_expansion_word_effect ready n prep.live (prep.index.trans index)
  have afterStore : written.rip = expandPC base 0x103 := by
    rw [show written.rip = _ from appendedPC, before, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have current : written.regs.get .r12 = BitVec.ofNat 64 (n.val + 4) :=
    (regs _ (by decide)).trans (prep.index.trans index)
  obtain ⟨finishRegs, finishMem, finishLive, cursor⟩ :=
    expand_word_latch_effect base written n active current afterStore access.loop
  have memory : out.mem = written.mem := finishMem
  have after (r : GPR) (count : r ≠ .r12) (word : r ≠ .r14) : out.regs.get r = ready.regs.get r := by
    rw [show out.regs = _ from finishRegs, Regs.get_set_ne _ _ _ _ count.symm]
    exact regs r word
  have stack : out.regs.get .rsp = s.regs.get .rsp :=
    (after _ (by decide) (by decide)).trans prep.stack
  let newWord := (ready.regs.get .r14).setWidth 32 ^^^ rawWord ready n.val
  have wrote : out.mem = ready.mem.writeSize .d (rawWordAddress s (n.val + 4)) (newWord.setWidth 64) := by
    rw [memory, show written.mem = _ from stored, address]
  refine ⟨⟨?_, ?_, ?_, (after _ (by decide) (by decide)).trans prep.schedule,
    (after _ (by decide) (by decide)).trans prep.roundConstant, stack, finishLive, ?_⟩, cursor⟩
  · unfold rawWord
    have target : rawWordAddress out (n.val + 4) = rawWordAddress s (n.val + 4) := by unfold rawWordAddress; rw [stack]
    rw [target, wrote, byteView_read32, byteView_write32, read32_write32]
    have backward : rawWord ready n.val = rawWord s n.val := words ⟨n.val, by have := n.isLt; omega⟩
    unfold newWord
    rw [prep.value, backward]
    by_cases useRcon : rotateExpansionWord n
    · have rotates : (n.val + 4) % 4 = 0 := by unfold rotateExpansionWord at useRcon; omega
      simp only [scheduleWord, if_pos useRcon, if_pos rotates]
      ac_rfl
    · have stays : ¬(n.val + 4) % 4 = 0 := by unfold rotateExpansionWord at useRcon; omega
      simp only [scheduleWord, if_neg useRcon, if_neg stays]
      ac_rfl
  · intro i diff
    apply raw_read_stable s out i.val stack
    intro j
    have away : 4 ≤ (rawWordAddress s i.val + BitVec.ofNat 64 j.val - rawWordAddress s (n.val + 4)).toNat := by
      unfold rawWordAddress
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left]
      have apart (i : Fin 44) (n : Fin 40) (j : Fin 4) :
          i.val ≠ n.val + 4 → 4 ≤ (BitVec.ofNat 64 (4 * i.val + j.val) - BitVec.ofNat 64 (4 * (n.val + 4))).toNat := by
        intro different
        have sizeI := i.isLt
        have sizeN := n.isLt
        have sizeJ := j.isLt
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i.val + j.val < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 4 * (n.val + 4) < 2 ^ 64)]
        by_cases larger : n.val + 4 < i.val
        · have reduction : 2 ^ 64 - 4 * (n.val + 4) + (4 * i.val + j.val) =
              2 ^ 64 + (4 * i.val + j.val - 4 * (n.val + 4)) := by omega
          rw [reduction, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          omega
      exact apart i n j diff
    rw [wrote, ← byteView_read, byteView_write32, read8_write32_outside _ _ _ _ away, byteView_read]
    exact prep.frame _ (raw_byte_outside_subword s i j)
  · rw [show out.regs = _ from finishRegs, Regs.get_set_same]
  · intro p away
    have fits : 4 * (n.val + 4) + 4 ≤ 176 := by have := n.isLt; omega
    have geometry : 4 ≤ (p - rawWordAddress s (n.val + 4)).toNat := region_store_delta _ _ _ _ _ fits away.words
    rw [wrote, ← byteView_read, byteView_write32, read8_write32_outside _ _ _ _ geometry, byteView_read]
    exact prep.frame p away.temporary

end Crypto.AES128CTR.X86_64
