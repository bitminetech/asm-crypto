import Proofs.KzgRootsOfUnity.Qualified.X86Exponent
import Proofs.KzgFrFromU64.X86Memory

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86
open Crypto.X86_64 (read64_write64)
open Crypto.HMACSHA256.X86_64 (store64_outside)

theorem word_separate (m : Mem) (base value : Val) (read write : Nat)
    (limit : max read write + 8 < 2 ^ 64) (apart : read + 8 ≤ write ∨ write + 8 ≤ read) :
    (m.writeSize .q (base + BitVec.ofNat 64 write) value).readSize .q (base + BitVec.ofNat 64 read) =
      m.readSize .q (base + BitVec.ofNat 64 read) := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  apply store64_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Crypto.ARM64.Imported.bv_add_sub_add_left,
    BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : read + i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : write < 2 ^ 64)]
  omega

attribute [local irreducible] Mem.readSize Mem.writeSize

set_option maxHeartbeats 2000000 in
theorem stored_word (s : Cpu) (i : Fin 4) :
    (storeExponentWords s).readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) = shiftedWord s i := by
  let p := s.regs.get .rsp
  have low (m : Mem) (word : Val) (off : Nat) (inside : 8 ≤ off) (limit : off + 8 < 2 ^ 64) :
      (m.writeSize .q (p + BitVec.ofNat 64 off) word).readSize .q p = m.readSize .q p := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      using word_separate m p word 0 off (by omega) (.inl inside)
  let lowMem := s.mem.writeSize .q p (s.regs.get .r8)
  let midMem := lowMem.writeSize .q (p + BitVec.ofNat 64 8) (s.regs.get .r9)
  let hiMem := midMem.writeSize .q (p + BitVec.ofNat 64 16) (s.regs.get .r10)
  let endMem := hiMem.writeSize .q (p + BitVec.ofNat 64 24) (s.regs.get .r11)
  change endMem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = shiftedWord s i
  fin_cases i
  · simp only [Fin.val_mk, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    change endMem.readSize .q p = s.regs.get .r8
    exact (low hiMem (s.regs.get .r11) 24 (by decide) (by decide)).trans
      ((low midMem (s.regs.get .r10) 16 (by decide) (by decide)).trans
        ((low lowMem (s.regs.get .r9) 8 (by decide) (by decide)).trans
          (read64_write64 s.mem p (s.regs.get .r8))))
  · change endMem.readSize .q (p + BitVec.ofNat 64 8) = s.regs.get .r9
    exact (word_separate hiMem p (s.regs.get .r11) 8 24 (by decide) (.inl (by decide))).trans
      ((word_separate midMem p (s.regs.get .r10) 8 16 (by decide) (.inl (by decide))).trans
        (read64_write64 lowMem (p + BitVec.ofNat 64 8) (s.regs.get .r9)))
  · change endMem.readSize .q (p + BitVec.ofNat 64 16) = s.regs.get .r10
    exact (word_separate hiMem p (s.regs.get .r11) 16 24 (by decide) (.inl (by decide))).trans
      (read64_write64 midMem (p + BitVec.ofNat 64 16) (s.regs.get .r10))
  · change endMem.readSize .q (p + BitVec.ofNat 64 24) = s.regs.get .r11
    exact read64_write64 hiMem (p + BitVec.ofNat 64 24) (s.regs.get .r11)

theorem word_after_link (m : Mem) (sp link : Val) (i : Fin 4) :
    (m.writeSize .q (sp - 8#64) link).readSize .q (sp + BitVec.ofNat 64 (8 * i.val)) =
      m.readSize .q (sp + BitVec.ofNat 64 (8 * i.val)) := by
  have layout : sp + BitVec.ofNat 64 (8 * i.val) = (sp - 8#64) + BitVec.ofNat 64 (8 + 8 * i.val) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change _ = (sp - 8#64 + 8#64) + _
    rw [BitVec.sub_add_cancel]
  rw [layout]
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    word_separate m (sp - 8#64) link (8 + 8 * i.val) 0 (by have := i.isLt; omega) (.inr (by omega))

theorem store_exponent_outside (s : Cpu) (p : Val) (apart : 32 ≤ (p - s.regs.get .rsp).toNat) :
    (storeExponentWords s).read p = s.mem.read p := by
  let sp := s.regs.get .rsp
  have outside (off : Nat) (fits : off + 8 ≤ 32) :
      8 ≤ (p - (sp + BitVec.ofNat 64 off)).toNat :=
    Crypto.Kzg.FrFromU64.X86_64.outside_offset sp p 32 off 8 fits apart
  unfold storeExponentWords
  have a : 8 ≤ (p - (sp + 24#64)).toNat := outside 24 (by decide)
  have b : 8 ≤ (p - (sp + 16#64)).toNat := outside 16 (by decide)
  have c : 8 ≤ (p - (sp + 8#64)).toNat := outside 8 (by decide)
  have d : 8 ≤ (p - sp).toNat := (by decide : 8 ≤ 32).trans apart
  rw [store64_outside _ _ _ _ a, store64_outside _ _ _ _ b, store64_outside _ _ _ _ c, store64_outside _ _ _ _ d]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
