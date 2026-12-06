import Proofs.SHA512Block.RISCV64InputBlock
import Proofs.SHA512Block.RISCV64ScheduleReference

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Memory)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Reference.SHA512Block (Block Word)
open EthLib.Base.ByteOrder (ofBE)

def loadWords (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => runInputWord (loadWords s n)

def messageWord (m : Memory) (base : Addr) (i : Nat) : Word :=
  BitVec.ofNat 64 (ofBE (inputBytes m (base + wordOffset i) 8))

private theorem inputBytes_agree (m t : Memory) (a : Addr) (n : Nat)
    (same : ∀ j < n, m.read8 (a + BitVec.ofNat 64 j) = t.read8 (a + BitVec.ofNat 64 j)) :
    inputBytes m a n = inputBytes t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first : m.read8 a = t.read8 a := by simpa using same 0 (by omega)
    have rest (j : Nat) (bound : j < n) :
        m.read8 (a + 1#64 + BitVec.ofNat 64 j) = t.read8 (a + 1#64 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1 = 1#64 from rfl, ← BitVec.ofNat_add]
      exact same _ (by omega)
    simp only [inputBytes, first, ih _ rest]

structure InitialScheduleLayout (s : CPU) : Prop where
  disjoint : ∀ i < 128,
    128 ≤ (s.reg 11#5 + BitVec.ofNat 64 i - s.reg 25#5).toNat

structure LoadProgress (s out : CPU) (seen : Nat) : Prop where
  memory : out.mem = writeWords s.mem (s.reg 25#5) (messageWord s.mem (s.reg 11#5)) seen
  source : out.reg 11#5 = s.reg 11#5 + wordOffset seen
  target : out.reg 25#5 = s.reg 25#5 + wordOffset seen
  count : out.reg 28#5 = BitVec.ofNat 64 (16 - seen)
  pc : out.pc = s.pc + (if seen = 16 then 0x22#64 else 0#64)

private theorem nextOffset (n : Nat) : wordOffset n + 8#64 = wordOffset (n + 1) := by
  change BitVec.ofNat 64 (8*n) + BitVec.ofNat 64 8 = BitVec.ofNat 64 (8*(n+1))
  rw [← BitVec.ofNat_add, Nat.mul_succ]

private theorem loadWord_current (s out : CPU) (layout : InitialScheduleLayout s)
    (n : Nat) (fit : n < 16) (progress : LoadProgress s out n) :
    BitVec.ofNat 64 (ofBE (inputBytes out.mem (out.reg 11#5) 8)) =
      messageWord s.mem (s.reg 11#5) n := by
  rw [progress.source, messageWord]
  congr 2
  apply inputBytes_agree
  intro j hj
  rw [progress.memory]
  apply read8_of_cell
  apply writeWords_outside
  rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
  exact (by omega : 8*n ≤ 128).trans (layout.disjoint _ (by omega))

attribute [local irreducible] runInputWord

theorem loadWords_effect (s : CPU) (layout : InitialScheduleLayout s) (start : s.reg 28#5 = 16#64)
    (seen : Nat) (fit : seen ≤ 16) : LoadProgress s (loadWords s seen) seen := by
  induction seen with
  | zero => exact ⟨rfl, by simp [loadWords, wordOffset], by simp [loadWords, wordOffset],
      start, by simp [loadWords]⟩
  | succ n ih =>
    let before := loadWords s n
    have progress := ih (by omega)
    have count : before.reg 28#5 = BitVec.ofNat 64 (15-n+1) := by
      rw [progress.count]
      congr 1
      omega
    have step := inputWord_effect before (15-n) (by omega) count
    have atPC : before.pc = s.pc := by
      simpa [show n ≠ 16 by omega] using progress.pc
    have final : 15 - n = 0 ↔ n + 1 = 16 := by omega
    constructor
    · change (runInputWord before).mem = _
      rw [step.1, loadWord_current s before layout n (by omega) progress,
        progress.memory, progress.target]
      rfl
    · change (runInputWord before).reg 11#5 = _
      rw [step.2.1, progress.source, BitVec.add_assoc, nextOffset]
    · change (runInputWord before).reg 25#5 = _
      rw [step.2.2.1, progress.target, BitVec.add_assoc, nextOffset]
    · change (runInputWord before).reg 28#5 = _
      rw [step.2.2.2.1, show 15-n = 16-(n+1) by omega]
    · change (runInputWord before).pc = _
      rw [step.2.2.2.2, atPC]
      simp only [final]

theorem loadWords_stored (s : CPU) (block : Block)
    (layout : InitialScheduleLayout s) (count : s.reg 28#5 = 16#64)
    (encoded : ∀ i : Fin 16, messageWord s.mem (s.reg 11#5) i.val = block.get i) :
    StoredSchedule (loadWords s 16).mem (s.reg 25#5) block.toArray := by
  intro i hi
  have inside : i < 16 := by simpa using hi
  rw [(loadWords_effect s layout count 16 (by decide)).memory]
  change (writeWords s.mem (s.reg 25#5) (messageWord s.mem (s.reg 11#5)) 16).read64
    (s.reg 25#5 + BitVec.ofNat 64 (8*i)) = _
  rw [writeWords_word _ _ _ 16 i inside (by decide)]
  exact (encoded ⟨i, inside⟩).trans (by rw [getElem!_pos block.toArray i hi]; rfl)

end Crypto.SHA512Block.RISCV64
