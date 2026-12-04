import Proofs.AES128GHASH.RISCV64.EntryEffect
import Proofs.HMACSHA256.ARM64Memory

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)

def stackFloor (s : CPU) : Addr := s.reg 2#5 - 32#64
def savedWord (s : CPU) (i : Nat) : Addr := if i = 0 then s.reg 8#5 else s.reg 9#5

theorem entry_saved_words (s : CPU) :
    (runDecoded enterCode s).mem = writeWords s.mem (stackFloor s + 16#64) (savedWord s) 2 := by
  rw [(enter_effect s).memory]
  simp only [writeWords, savedWord, Nat.reduceMul, if_true, Nat.one_ne_zero, if_false, BitVec.add_zero, stackFloor,
    BitVec.add_assoc]
  rfl

theorem entry_saved_pair (s : CPU) :
    (runDecoded enterCode s).mem.read64 (stackFloor s + 16#64) = s.reg 8#5 ∧
    (runDecoded enterCode s).mem.read64 (stackFloor s + 24#64) = s.reg 9#5 := by
  rw [entry_saved_words]
  have left := writeWords_word s.mem (stackFloor s + 16#64) (savedWord s) 2 0 (by decide) (by decide)
  have right := writeWords_word s.mem (stackFloor s + 16#64) (savedWord s) 2 1 (by decide) (by decide)
  exact ⟨by simpa [savedWord] using left, by simpa [savedWord, BitVec.add_assoc] using right⟩

theorem entry_memory_frame (s : CPU) (p : Addr) (outside : 32 ≤ (p - stackFloor s).toNat) :
    (runDecoded enterCode s).mem.cells p = s.mem.cells p := by
  rw [entry_saved_words]
  apply writeWords_outside _ _ _ 2
  rw [← BitVec.sub_sub, BitVec.toNat_sub_of_le]
  · change 16 ≤ (p - stackFloor s).toNat - 16
    omega
  · rw [BitVec.le_def]
    exact Nat.le_trans (by decide : (16#64).toNat ≤ 32) outside

#print axioms entry_saved_pair
end AES128GHASH.RV64
