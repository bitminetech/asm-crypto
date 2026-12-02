import Proofs.AES128CTR.RISCV64RawStep
import Proofs.AES128CTR.ExpansionPrefix

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Key)
open Crypto.ARM64.Imported (read8_of_cell)
open EthLib.Cryptography.Aes (xtimes)

def runRawExpansion (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => if fits : n < 40 then executeExpandWord (runRawExpansion s n) ⟨n, fits⟩ else runRawExpansion s n

def RawExpansionAccess (s : CPU) (n : Nat) : Prop :=
  ∀ i : Fin 40, i.val < n → ExpandWordAccess (runRawExpansion s i.val) i

structure ExpansionConstants (s : CPU) : Prop where
  bytes : ∀ i : Fin 10, UInt8.ofBitVec (s.mem.read8 (s.reg 20#5 + BitVec.ofNat 64 i.val)) = Nat.repeat xtimes i.val 1
  outside : ∀ i : Fin 10, OutsideRawExpansion s (s.reg 20#5 + BitVec.ofNat 64 i.val)

structure RawExpansionProgress (base : BitVec 64) (s out : CPU) (key : AES128Key) (n : Nat) : Prop where
  words : ∀ i : Fin 44, i.val < 4 + n → rawWord out i.val = (expandWordsPrefix key n).getD i.val 0
  cursor : out.reg 19#5 = BitVec.ofNat 64 (n + 4)
  schedule : out.reg 18#5 = s.reg 18#5
  roundConstant : out.reg 20#5 = s.reg 20#5 + BitVec.ofNat 64 ((n + 3) / 4)
  stack : out.reg 2#5 = s.reg 2#5
  pc : out.pc = expandPC base (if n < 40 then 0x36 else 0xac)
  exterior : ∀ p, OutsideRawExpansion s p → out.mem.cells p = s.mem.cells p

private theorem raw_outside_after {s out : CPU} (sp : out.reg 2#5 = s.reg 2#5)
    (p : BitVec 64) (away : OutsideRawExpansion s p) : OutsideRawExpansion out p := by
  have pointer : subWordBuffer out = subWordBuffer s := congrArg (· + 176#64) sp
  exact ⟨⟨by rw [pointer]; exact away.temporary.buffer, by rw [sp]; exact away.temporary.stack⟩,
    by rw [sp]; exact away.words⟩

attribute [local irreducible] executeExpandWord

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem raw_expansion_effect (base : BitVec 64) (s : CPU) (key : AES128Key) (n : Nat) (bound : n ≤ 40)
    (pc : s.pc = expandPC base 0x36) (aligned : base.toNat % 2 = 0) (index : s.reg 19#5 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → rawWord s i.val = (initialWords key).getD i.val 0)
    (constants : ExpansionConstants s) (access : RawExpansionAccess s n) :
    RawExpansionProgress base s (runRawExpansion s n) key n := by
  induction n with
  | zero =>
    refine ⟨initial, index, rfl, ?_, rfl, pc, fun _ _ => rfl⟩
    exact (BitVec.add_zero _).symm
  | succ n ih =>
    let i : Fin 40 := ⟨n, by omega⟩
    let prior := runRawExpansion s n
    let out := executeExpandWord prior i
    have previous := ih (by omega) (fun j h => access j (by omega))
    have cursor : prior.pc = expandPC base 0x36 := by
      rw [show prior.pc = _ from previous.pc, if_pos (show n < 40 by omega)]
    have step := expand_word_effect base prior i cursor previous.cursor aligned (access i (Nat.lt_succ_self n))
    rw [show runRawExpansion s (n + 1) = out from dif_pos (show n < 40 by omega)]
    refine ⟨?_, step.cursor, step.schedule.trans previous.schedule, ?_, step.stack.trans previous.stack, step.pc, ?_⟩
    · intro word written
      by_cases latest : word.val = n + 4
      · have previousWord : rawWord prior (n + 3) = (expandWordsPrefix key n).getD (n + 3) 0 :=
          previous.words ⟨n + 3, by omega⟩ (by change n + 3 < 4 + n; omega)
        have back : rawWord prior n = (expandWordsPrefix key n).getD n 0 :=
          previous.words ⟨n, by omega⟩ (by change n < 4 + n; omega)
        have last : (expandWordsPrefix key (n + 1)).getD (n + 4) 0 =
            scheduleWord (n + 4) ((expandWordsPrefix key n).getD (n + 3) 0) ((expandWordsPrefix key n).getD n 0)
              (Nat.repeat xtimes (n / 4) 1) := by
          rw [show n + 4 = 4 + n by omega]
          simpa only [show 4 + n - 1 = n + 3 by omega, show 4 + n - 4 = n by omega,
            show (4 + n) / 4 - 1 = n / 4 by omega] using expandWordsPrefix_last key n
        rw [latest, show rawWord out (n + 4) = _ from step.value, previousWord, back, last]
        by_cases rotate : n % 4 = 0
        · let r : Fin 10 := ⟨n / 4, by omega⟩
          have offset : (n + 3) / 4 = r.val := by dsimp only [r]; omega
          rw [previous.roundConstant, offset]
          have observed := read8_of_cell _ (previous.exterior _ (constants.outside r))
          rw [show prior.mem.read8 (s.reg 20#5 + BitVec.ofNat 64 r.val) = _ from observed, constants.bytes r]
        · have inactive : ¬(n + 4) % 4 = 0 := by omega
          have skip : ¬(i.val + 4) % 4 = 0 := inactive
          simp only [scheduleWord, if_neg inactive, if_neg skip]
      · have earlier : word.val < 4 + n := by omega
        rw [step.previous word latest, previous.words word earlier, expandWordsPrefix_previous key n word.val earlier]
    · rw [step.roundConstant, previous.roundConstant, BitVec.add_assoc]
      by_cases rotate : n % 4 = 0
      · have active : i.val % 4 = 0 := rotate
        rw [if_pos active, ← show BitVec.ofNat 64 1 = 1#64 from rfl, ← BitVec.ofNat_add]
        rw [show (n + 3) / 4 + 1 = (n + 1 + 3) / 4 by omega]
      · have inactive : ¬i.val % 4 = 0 := rotate
        rw [if_neg inactive, BitVec.add_zero, show (n + 3) / 4 = (n + 1 + 3) / 4 by omega]
    · intro p away
      exact (step.frame p (raw_outside_after previous.stack p away)).trans (previous.exterior p away)

end Crypto.AES128CTR.RISCV64
