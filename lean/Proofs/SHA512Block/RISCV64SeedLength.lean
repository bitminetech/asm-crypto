import Proofs.SHA512Block.RISCV64SeedLengthReverse

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (read8_write8 address_delta cells_write8_outside)

def runLengthReverse (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute lengthReverseCycle (runLengthReverse s n)

def reverseSeedLength (m : Arm64.Memory) (base : Addr) : Nat → Arm64.Memory
  | 0 => m
  | n + 1 => reverseLengthPair (reverseSeedLength m base n) base (BitVec.ofNat 64 n)

structure SeedLengthReverseView (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = reverseSeedLength s.mem (s.reg 28#5) n
  pc : out.pc = s.pc + (if n < 4 then 0#64 else 52#64)
  pointer : out.reg 28#5 = s.reg 28#5
  index : out.reg 7#5 = BitVec.ofNat 64 n

set_option maxRecDepth 8192 in
theorem lengthReverse_effect (s : CPU) (index : s.reg 7#5 = 0#64) (n : Nat)
    (bound : n ≤ 4) : SeedLengthReverseView s (runLengthReverse s n) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [runLengthReverse], rfl, index⟩
  | succ n ih =>
    let mid := runLengthReverse s n
    let i : Fin 4 := ⟨n, by omega⟩
    have previous := ih (by omega)
    have one := lengthReverseCycle_effect mid i previous.index
    have pc : mid.pc = s.pc := previous.pc.trans (by simp [show n < 4 by omega])
    have mem : mid.mem = _ := previous.memory
    have pointer : mid.reg 28#5 = _ := previous.pointer
    change SeedLengthReverseView s (execute lengthReverseCycle mid) (n + 1)
    refine ⟨?_, ?_, one.pointer.trans pointer, one.index⟩
    · rw [one.memory, mem, pointer]
      rfl
    · rw [one.pc, pc]

private theorem swap_outside (m : Arm64.Memory) (a b p : Addr) (first : p ≠ a) (second : p ≠ b) :
    (swapOctets m a b).cells p = m.cells p :=
  (cells_write8_outside _ _ _ _ second).trans (cells_write8_outside _ _ _ _ first)

theorem reverseSeedLength_outside (m : Arm64.Memory) (base p : Addr) (n : Nat) (bound : n ≤ 4)
    (outside : 16 ≤ (p - base).toNat) :
    (reverseSeedLength m base n).cells p = m.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have left : 7#64 - BitVec.ofNat 64 n = BitVec.ofNat 64 (7 - n) := by
      have byIndex : ∀ i : Fin 4, 7#64 - BitVec.ofNat 64 i.val = BitVec.ofNat 64 (7 - i.val) := by decide +kernel
      exact byIndex ⟨n, by omega⟩
    have notWithin : ∀ j < 16, p ≠ base + BitVec.ofNat 64 j := by
      intro j small equal
      rw [equal, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)] at outside
      omega
    rw [reverseSeedLength, reverseLengthPair, left, BitVec.add_comm (BitVec.ofNat 64 (7 - n)) base,
      BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact (swap_outside _ _ _ p (notWithin _ (by omega)) (notWithin _ (by omega))).trans
      ((swap_outside _ _ _ p (notWithin _ (by omega)) (notWithin _ (by omega))).trans (ih (by omega)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem seedLength_bigEndian (s : CPU) (i : Fin 16) :
    (reverseSeedLength (littleSeedLength s 8) (s.reg 28#5) 4).read8
      (s.reg 28#5 + BitVec.ofNat 64 i.val) = if i.val = 14 then 1#8 else 0#8 := by
  fin_cases i <;>
    simp (config := {decide := true}) [reverseSeedLength, reverseLengthPair, swapOctets,
      read8_write8, littleSeedLength, storeLengthOctets, ← BitVec.add_assoc, BitVec.add_comm]

end Crypto.SHA512Block.RISCV64
