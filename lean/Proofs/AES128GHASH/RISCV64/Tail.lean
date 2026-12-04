import Proofs.AES128GHASH.RISCV64.TailCode
import Proofs.ARM64.ImportedMemory

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.ARM64.Imported (address_delta cells_write8_outside read8_write8)

def runCopies (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => runDecoded copyTailByte (runCopies s n)

structure CopyPrefix (s out : CPU) (length n : Nat) : Prop where
  pc : out.pc = if 0 < n ∧ n = length then s.pc + 22#64 else s.pc
  source : out.reg 12#5 = s.reg 12#5
  stack : out.reg 2#5 = s.reg 2#5
  extent : out.reg 13#5 = BitVec.ofNat 64 length
  index : out.reg 5#5 = BitVec.ofNat 64 n
  bytes : ∀ i, i < n → out.mem.read8 (s.reg 2#5 + BitVec.ofNat 64 i) =
    s.mem.read8 (s.reg 12#5 + BitVec.ofNat 64 i)
  frame : ∀ p, n ≤ (p - s.reg 2#5).toNat → out.mem.cells p = s.mem.cells p

theorem copied_prefix (s : CPU) (length n : Nat)
    (lengthReg : s.reg 13#5 = BitVec.ofNat 64 length) (indexZero : s.reg 5#5 = 0#64)
    (short : length < 16) (bound : n ≤ length)
    (apart : ∀ i, i < length → length ≤ (s.reg 12#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat) :
    CopyPrefix s (runCopies s n) length n := by
  induction n with
  | zero =>
    exact ⟨by simp [runCopies], rfl, rfl, lengthReg, indexZero, fun _ h => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    let middle := runCopies s n
    let out := runDecoded copyTailByte middle
    have previous : CopyPrefix s middle length n := ih (by omega)
    obtain ⟨mem, index, extent, stack, source, pc⟩ := copy_byte_effect middle
    have update : out.mem = middle.mem.write8 (middle.reg 2#5 + middle.reg 5#5)
        (middle.mem.read8 (middle.reg 12#5 + middle.reg 5#5)) := mem
    have sourceByte : middle.mem.read8 (middle.reg 12#5 + middle.reg 5#5) =
        s.mem.read8 (s.reg 12#5 + BitVec.ofNat 64 n) := by
      rw [previous.source, previous.index]
      unfold Arm64.Memory.read8
      rw [previous.frame _ (Nat.le_trans (by omega) (apart n (by omega)))]
    have indexed : out.reg 5#5 = BitVec.ofNat 64 (n + 1) := by
      change out.reg 5#5 = _
      rw [show out.reg 5#5 = _ from index, previous.index, BitVec.ofNat_add]
    refine ⟨?_, source.trans previous.source, stack.trans previous.stack, extent.trans previous.extent, indexed, ?_, ?_⟩
    · have atTop : middle.pc = s.pc := by
        simpa [show ¬(0 < n ∧ n = length) by omega] using previous.pc
      have carry : (middle.reg 5#5 + 1#64).toNat < (middle.reg 13#5).toNat ↔ n + 1 < length := by
        rw [← show out.reg 5#5 = _ from index, indexed, previous.extent]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n + 1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show length < 2 ^ 64 by omega)]
      change out.pc = _
      rw [show out.pc = _ from pc, atTop, if_congr carry rfl rfl]
      by_cases last : n + 1 = length
      · simp [last, show length ≠ 0 by omega]
      · simp [last, show n + 1 < length by omega]
    · intro i hi
      change out.mem.read8 _ = _
      rw [update, sourceByte, previous.stack, previous.index, read8_write8]
      by_cases last : i = n
      · subst i
        simp
      · have different : s.reg 2#5 + BitVec.ofNat 64 i ≠ s.reg 2#5 + BitVec.ofNat 64 n := by
          intro eq
          have bits := (BitVec.add_right_inj _).mp eq
          have nums := congrArg BitVec.toNat bits
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at nums
          exact last nums
        rw [if_neg different]
        exact previous.bytes i (by omega)
    · intro p outside
      change out.mem.cells p = _
      rw [update, previous.stack, previous.index]
      have different : p ≠ s.reg 2#5 + BitVec.ofNat 64 n := by
        intro eq
        rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at outside
        omega
      rw [cells_write8_outside _ _ _ _ different]
      exact previous.frame p (by omega)

#print axioms copied_prefix
end AES128GHASH.RV64
