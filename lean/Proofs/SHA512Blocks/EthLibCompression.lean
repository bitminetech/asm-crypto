import Reference.SHA512Blocks
import EthLib.Cryptography.Hash.Sha512
import Mathlib.Tactic.IntervalCases

namespace Crypto.Reference.SHA512Blocks

open Crypto.Reference.SHA512Block
open EthLib.Cryptography.Hash.Sha512 (Window)

def toEthLib (s : State) : EthLib.Cryptography.Hash.Sha512.State :=
  ⟨(UInt64.ofBitVec s.a), (UInt64.ofBitVec s.b), (UInt64.ofBitVec s.c), (UInt64.ofBitVec s.d),
    (UInt64.ofBitVec s.e), (UInt64.ofBitVec s.f), (UInt64.ofBitVec s.g), (UInt64.ofBitVec s.h)⟩

def fromEthLib (s : EthLib.Cryptography.Hash.Sha512.State) : State :=
  ⟨s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec,
    s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec⟩

@[simp] theorem fromEthLib_toEthLib (s : State) : fromEthLib (toEthLib s) = s := by
  cases s
  rfl

@[simp] theorem toEthLib_fromEthLib (s : EthLib.Cryptography.Hash.Sha512.State) : toEthLib (fromEthLib s) = s := by
  cases s
  rfl

private theorem bigSigma0_agrees (x : Word) :
    EthLib.Cryptography.Hash.Sha512.bigSigma0 (UInt64.ofBitVec x) = (UInt64.ofBitVec (bigSigma0 x)) := by
  apply UInt64.toBitVec_inj.mp
  simp [EthLib.Cryptography.Hash.Sha512.bigSigma0, EthLib.Cryptography.Hash.Sha512.rotr, EthLib.Cryptography.Hash.Sha512.WORD_BITS, bigSigma0, BitVec.rotateRight_def]

private theorem bigSigma1_agrees (x : Word) :
    EthLib.Cryptography.Hash.Sha512.bigSigma1 (UInt64.ofBitVec x) = (UInt64.ofBitVec (bigSigma1 x)) := by
  apply UInt64.toBitVec_inj.mp
  simp [EthLib.Cryptography.Hash.Sha512.bigSigma1, EthLib.Cryptography.Hash.Sha512.rotr, EthLib.Cryptography.Hash.Sha512.WORD_BITS, bigSigma1, BitVec.rotateRight_def]

private theorem smallSigma0_agrees (x : Word) :
    EthLib.Cryptography.Hash.Sha512.smallSigma0 (UInt64.ofBitVec x) = (UInt64.ofBitVec (smallSigma0 x)) := by
  apply UInt64.toBitVec_inj.mp
  simp [EthLib.Cryptography.Hash.Sha512.smallSigma0, EthLib.Cryptography.Hash.Sha512.rotr, EthLib.Cryptography.Hash.Sha512.shr, EthLib.Cryptography.Hash.Sha512.WORD_BITS, smallSigma0, BitVec.rotateRight_def]

private theorem smallSigma1_agrees (x : Word) :
    EthLib.Cryptography.Hash.Sha512.smallSigma1 (UInt64.ofBitVec x) = (UInt64.ofBitVec (smallSigma1 x)) := by
  apply UInt64.toBitVec_inj.mp
  simp [EthLib.Cryptography.Hash.Sha512.smallSigma1, EthLib.Cryptography.Hash.Sha512.rotr, EthLib.Cryptography.Hash.Sha512.shr, EthLib.Cryptography.Hash.Sha512.WORD_BITS, smallSigma1, BitVec.rotateRight_def]

private theorem round_agrees (s : State) (w k : Word) :
    EthLib.Cryptography.Hash.Sha512.round (toEthLib s) (UInt64.ofBitVec k) (UInt64.ofBitVec w) = toEthLib (round w k s) := by
  simp only [EthLib.Cryptography.Hash.Sha512.round, toEthLib, round, bigSigma0_agrees, bigSigma1_agrees]
  rfl

private theorem constant_agrees (i : Fin 80) :
    EthLib.Cryptography.Hash.Sha512.K[i] = (UInt64.ofBitVec (roundConstant i)) := by
  revert i
  decide +kernel

private theorem toUInt64_add (x y : Word) :
    (UInt64.ofBitVec (x + y)) = (UInt64.ofBitVec x) + (UInt64.ofBitVec y) := rfl

private def schedulePrefix (block : Block) : Nat → Array Word
  | 0 => block.toArray
  | n + 1 => extendSchedule (schedulePrefix block n) (16 + n)

private theorem prefix_size (block : Block) (n : Nat) : (schedulePrefix block n).size = 16 + n := by
  induction n with
  | zero => simp [schedulePrefix]
  | succ n ih => simp [schedulePrefix, extendSchedule, ih, Nat.add_assoc]

private theorem prefix_get (block : Block) (n m i : Nat) (le : n ≤ m) (fit : i < 16 + n) :
    (schedulePrefix block m)[i]! = (schedulePrefix block n)[i]! := by
  induction m with
  | zero => rw [show n = 0 by omega]
  | succ m ih =>
    by_cases eq : n = m + 1
    · subst n
      rfl
    · rw [schedulePrefix, extendSchedule, getElem!_pos _ _ (by rw [Array.size_push, prefix_size]; omega),
        Array.getElem_push_lt (by rw [prefix_size]; omega), getElem!_pos _ _ (by rw [prefix_size]; omega)]
      simpa only [getElem!_pos (schedulePrefix block m) i (show i < (schedulePrefix block m).size by rw [prefix_size]; omega),
        getElem!_pos (schedulePrefix block n) i (show i < (schedulePrefix block n).size by rw [prefix_size]; omega)] using ih (by omega)

private theorem prefix_fold (block : Block) (n : Nat) :
    schedulePrefix block n = (List.range n).foldl (fun words i => extendSchedule words (16 + i)) block.toArray := by
  induction n with
  | zero => rfl
  | succ n h => simp [schedulePrefix, List.range_succ, List.foldl_append, ← h]

private theorem schedule_recurrence (block : Block) (i : Nat) (lo : 16 ≤ i) (hi : i < 80) :
    (messageSchedule block)[i]! =
      (messageSchedule block)[i-16]! + smallSigma0 (messageSchedule block)[i-15]! +
        (messageSchedule block)[i-7]! + smallSigma1 (messageSchedule block)[i-2]! := by
  have full : messageSchedule block = schedulePrefix block 64 := (prefix_fold block 64).symm
  let n := i - 16
  have index : i = 16 + n := by dsimp [n]; omega
  have earlier (j : Nat) (h : j < i) : (schedulePrefix block 64)[j]! = (schedulePrefix block n)[j]! :=
    prefix_get _ _ _ _ (by dsimp [n]; omega) (by omega)
  rw [full, prefix_get block (n + 1) 64 i (by dsimp [n]; omega) (by omega)]
  have push_at_size (xs : Array Word) (v : Word) : (xs.push v)[xs.size]! = v := by
    rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq]
  have last : i = (schedulePrefix block n).size := index.trans (prefix_size block n).symm
  conv_lhs =>
    rw [schedulePrefix, extendSchedule, ← index]
    enter [2]
    exact last
  rw [push_at_size]
  rw [earlier (i - 16) (by omega), earlier (i - 15) (by omega),
    earlier (i - 7) (by omega), earlier (i - 2) (by omega)]
  ac_rfl

private def window (word : Nat → Word) (start : Nat) : Window :=
  ⟨UInt64.ofBitVec (word (start + 0)), UInt64.ofBitVec (word (start + 1)), UInt64.ofBitVec (word (start + 2)), UInt64.ofBitVec (word (start + 3)), UInt64.ofBitVec (word (start + 4)), UInt64.ofBitVec (word (start + 5)), UInt64.ofBitVec (word (start + 6)), UInt64.ofBitVec (word (start + 7)), UInt64.ofBitVec (word (start + 8)), UInt64.ofBitVec (word (start + 9)), UInt64.ofBitVec (word (start + 10)), UInt64.ofBitVec (word (start + 11)), UInt64.ofBitVec (word (start + 12)), UInt64.ofBitVec (word (start + 13)), UInt64.ofBitVec (word (start + 14)), UInt64.ofBitVec (word (start + 15))⟩

private theorem next_agrees (block : Block) (start : Nat) (bound : start + 32 ≤ 80) :
    (window (fun i => (messageSchedule block)[i]!) start).next =
      window (fun i => (messageSchedule block)[i]!) (start + 16) := by
  let word (i : Nat) : Word := (messageSchedule block)[i]!
  have w0 : word (start + 16 + 0) =
      word (start + 0) + smallSigma0 (word (start + 1)) + word (start + 9) + smallSigma1 (word (start + 14)) := by
    simpa only [word, show start + 16 + 0 - 16 = start + 0 by omega,
      show start + 16 + 0 - 15 = start + 1 by omega,
      show start + 16 + 0 - 7 = start + 9 by omega,
      show start + 16 + 0 - 2 = start + 14 by omega] using
      schedule_recurrence block (start + 16 + 0) (by omega) (by omega)
  have w1 : word (start + 16 + 1) =
      word (start + 1) + smallSigma0 (word (start + 2)) + word (start + 10) + smallSigma1 (word (start + 15)) := by
    simpa only [word, show start + 16 + 1 - 16 = start + 1 by omega,
      show start + 16 + 1 - 15 = start + 2 by omega,
      show start + 16 + 1 - 7 = start + 10 by omega,
      show start + 16 + 1 - 2 = start + 15 by omega] using
      schedule_recurrence block (start + 16 + 1) (by omega) (by omega)
  have w2 : word (start + 16 + 2) =
      word (start + 2) + smallSigma0 (word (start + 3)) + word (start + 11) + smallSigma1 (word (start + 16 + 0)) := by
    simpa only [word, show start + 16 + 2 - 16 = start + 2 by omega,
      show start + 16 + 2 - 15 = start + 3 by omega,
      show start + 16 + 2 - 7 = start + 11 by omega,
      show start + 16 + 2 - 2 = start + 16 + 0 by omega] using
      schedule_recurrence block (start + 16 + 2) (by omega) (by omega)
  have w3 : word (start + 16 + 3) =
      word (start + 3) + smallSigma0 (word (start + 4)) + word (start + 12) + smallSigma1 (word (start + 16 + 1)) := by
    simpa only [word, show start + 16 + 3 - 16 = start + 3 by omega,
      show start + 16 + 3 - 15 = start + 4 by omega,
      show start + 16 + 3 - 7 = start + 12 by omega,
      show start + 16 + 3 - 2 = start + 16 + 1 by omega] using
      schedule_recurrence block (start + 16 + 3) (by omega) (by omega)
  have w4 : word (start + 16 + 4) =
      word (start + 4) + smallSigma0 (word (start + 5)) + word (start + 13) + smallSigma1 (word (start + 16 + 2)) := by
    simpa only [word, show start + 16 + 4 - 16 = start + 4 by omega,
      show start + 16 + 4 - 15 = start + 5 by omega,
      show start + 16 + 4 - 7 = start + 13 by omega,
      show start + 16 + 4 - 2 = start + 16 + 2 by omega] using
      schedule_recurrence block (start + 16 + 4) (by omega) (by omega)
  have w5 : word (start + 16 + 5) =
      word (start + 5) + smallSigma0 (word (start + 6)) + word (start + 14) + smallSigma1 (word (start + 16 + 3)) := by
    simpa only [word, show start + 16 + 5 - 16 = start + 5 by omega,
      show start + 16 + 5 - 15 = start + 6 by omega,
      show start + 16 + 5 - 7 = start + 14 by omega,
      show start + 16 + 5 - 2 = start + 16 + 3 by omega] using
      schedule_recurrence block (start + 16 + 5) (by omega) (by omega)
  have w6 : word (start + 16 + 6) =
      word (start + 6) + smallSigma0 (word (start + 7)) + word (start + 15) + smallSigma1 (word (start + 16 + 4)) := by
    simpa only [word, show start + 16 + 6 - 16 = start + 6 by omega,
      show start + 16 + 6 - 15 = start + 7 by omega,
      show start + 16 + 6 - 7 = start + 15 by omega,
      show start + 16 + 6 - 2 = start + 16 + 4 by omega] using
      schedule_recurrence block (start + 16 + 6) (by omega) (by omega)
  have w7 : word (start + 16 + 7) =
      word (start + 7) + smallSigma0 (word (start + 8)) + word (start + 16 + 0) + smallSigma1 (word (start + 16 + 5)) := by
    simpa only [word, show start + 16 + 7 - 16 = start + 7 by omega,
      show start + 16 + 7 - 15 = start + 8 by omega,
      show start + 16 + 7 - 7 = start + 16 + 0 by omega,
      show start + 16 + 7 - 2 = start + 16 + 5 by omega] using
      schedule_recurrence block (start + 16 + 7) (by omega) (by omega)
  have w8 : word (start + 16 + 8) =
      word (start + 8) + smallSigma0 (word (start + 9)) + word (start + 16 + 1) + smallSigma1 (word (start + 16 + 6)) := by
    simpa only [word, show start + 16 + 8 - 16 = start + 8 by omega,
      show start + 16 + 8 - 15 = start + 9 by omega,
      show start + 16 + 8 - 7 = start + 16 + 1 by omega,
      show start + 16 + 8 - 2 = start + 16 + 6 by omega] using
      schedule_recurrence block (start + 16 + 8) (by omega) (by omega)
  have w9 : word (start + 16 + 9) =
      word (start + 9) + smallSigma0 (word (start + 10)) + word (start + 16 + 2) + smallSigma1 (word (start + 16 + 7)) := by
    simpa only [word, show start + 16 + 9 - 16 = start + 9 by omega,
      show start + 16 + 9 - 15 = start + 10 by omega,
      show start + 16 + 9 - 7 = start + 16 + 2 by omega,
      show start + 16 + 9 - 2 = start + 16 + 7 by omega] using
      schedule_recurrence block (start + 16 + 9) (by omega) (by omega)
  have w10 : word (start + 16 + 10) =
      word (start + 10) + smallSigma0 (word (start + 11)) + word (start + 16 + 3) + smallSigma1 (word (start + 16 + 8)) := by
    simpa only [word, show start + 16 + 10 - 16 = start + 10 by omega,
      show start + 16 + 10 - 15 = start + 11 by omega,
      show start + 16 + 10 - 7 = start + 16 + 3 by omega,
      show start + 16 + 10 - 2 = start + 16 + 8 by omega] using
      schedule_recurrence block (start + 16 + 10) (by omega) (by omega)
  have w11 : word (start + 16 + 11) =
      word (start + 11) + smallSigma0 (word (start + 12)) + word (start + 16 + 4) + smallSigma1 (word (start + 16 + 9)) := by
    simpa only [word, show start + 16 + 11 - 16 = start + 11 by omega,
      show start + 16 + 11 - 15 = start + 12 by omega,
      show start + 16 + 11 - 7 = start + 16 + 4 by omega,
      show start + 16 + 11 - 2 = start + 16 + 9 by omega] using
      schedule_recurrence block (start + 16 + 11) (by omega) (by omega)
  have w12 : word (start + 16 + 12) =
      word (start + 12) + smallSigma0 (word (start + 13)) + word (start + 16 + 5) + smallSigma1 (word (start + 16 + 10)) := by
    simpa only [word, show start + 16 + 12 - 16 = start + 12 by omega,
      show start + 16 + 12 - 15 = start + 13 by omega,
      show start + 16 + 12 - 7 = start + 16 + 5 by omega,
      show start + 16 + 12 - 2 = start + 16 + 10 by omega] using
      schedule_recurrence block (start + 16 + 12) (by omega) (by omega)
  have w13 : word (start + 16 + 13) =
      word (start + 13) + smallSigma0 (word (start + 14)) + word (start + 16 + 6) + smallSigma1 (word (start + 16 + 11)) := by
    simpa only [word, show start + 16 + 13 - 16 = start + 13 by omega,
      show start + 16 + 13 - 15 = start + 14 by omega,
      show start + 16 + 13 - 7 = start + 16 + 6 by omega,
      show start + 16 + 13 - 2 = start + 16 + 11 by omega] using
      schedule_recurrence block (start + 16 + 13) (by omega) (by omega)
  have w14 : word (start + 16 + 14) =
      word (start + 14) + smallSigma0 (word (start + 15)) + word (start + 16 + 7) + smallSigma1 (word (start + 16 + 12)) := by
    simpa only [word, show start + 16 + 14 - 16 = start + 14 by omega,
      show start + 16 + 14 - 15 = start + 15 by omega,
      show start + 16 + 14 - 7 = start + 16 + 7 by omega,
      show start + 16 + 14 - 2 = start + 16 + 12 by omega] using
      schedule_recurrence block (start + 16 + 14) (by omega) (by omega)
  have w15 : word (start + 16 + 15) =
      word (start + 15) + smallSigma0 (word (start + 16 + 0)) + word (start + 16 + 8) + smallSigma1 (word (start + 16 + 13)) := by
    simpa only [word, show start + 16 + 15 - 16 = start + 15 by omega,
      show start + 16 + 15 - 15 = start + 16 + 0 by omega,
      show start + 16 + 15 - 7 = start + 16 + 8 by omega,
      show start + 16 + 15 - 2 = start + 16 + 13 by omega] using
      schedule_recurrence block (start + 16 + 15) (by omega) (by omega)
  change (window word start).next = window word (start + 16)
  simp only [EthLib.Cryptography.Hash.Sha512.Window.next, window,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
    toUInt64_add, ← smallSigma0_agrees, ← smallSigma1_agrees]

private def runRounds (words : Nat → Word) (start count : Nat) (s : State) : State :=
  (List.range' start count).foldl (fun s i =>
    round (words i) (roundConstant ⟨i % 80, Nat.mod_lt _ (by decide)⟩) s) s

private theorem roundAt_agrees (words : Nat → Word) (i : Nat) (fit : i < 80) (s : State) :
    EthLib.Cryptography.Hash.Sha512.round (toEthLib s)
      (EthLib.Cryptography.Hash.Sha512.K[i]'fit) (UInt64.ofBitVec (words i)) =
      toEthLib (round (words i) (roundConstant ⟨i % 80, Nat.mod_lt _ (by decide)⟩) s) := by
  have idx : (⟨i % 80, Nat.mod_lt _ (by decide)⟩ : Fin 80) = ⟨i, fit⟩ := Fin.ext (Nat.mod_eq_of_lt fit)
  rw [idx]
  rw [show EthLib.Cryptography.Hash.Sha512.K[i]'fit =
    UInt64.ofBitVec (roundConstant ⟨i, fit⟩) from constant_agrees ⟨i, fit⟩]
  exact round_agrees _ _ _

private theorem rounds_agree (words : Nat → Word) (start : Nat) (bound : start + 16 ≤ 80) (s : State) :
    EthLib.Cryptography.Hash.Sha512.rounds (toEthLib s) (window words start) start bound =
      toEthLib (runRounds words start 16 s) := by
  unfold EthLib.Cryptography.Hash.Sha512.rounds
  dsimp only [window]
  simp only [roundAt_agrees words]
  rfl

private theorem first_schedule_words (block : Block) (i : Nat) (fit : i < 16) :
    (messageSchedule block)[i]! = block[i]'fit := by
  rw [show messageSchedule block = schedulePrefix block 64 from (prefix_fold block 64).symm,
    prefix_get block 0 64 i (by decide) (by omega)]
  change block.toArray[i]! = block[i]
  rw [getElem!_pos block.toArray i (by simpa using fit)]
  rfl

private theorem shift_byte (b : UInt8) (n : UInt64) (fit : n.toNat ≤ 56) :
    ((b.toUInt64 <<< n).toBitVec).toNat = b.toNat <<< n.toNat := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_umod]
  simp only [UInt64.toNat_toBitVec, UInt8.toNat_toUInt64]
  change ((b.toNat <<< (n.toNat % 64)) % 2 ^ 64) = b.toNat <<< n.toNat
  have offset : n.toNat < 64 := by omega
  have pow : 2 ^ n.toNat ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) fit
  have fits : b.toNat <<< n.toNat < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have bFit : b.toNat < 256 := b.toNat_lt_size
    calc
      b.toNat * 2 ^ n.toNat ≤ b.toNat * 2 ^ 56 := Nat.mul_le_mul_left _ pow
      _ < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt offset, Nat.mod_eq_of_lt fits]

private theorem join_byte (a : Nat) (b : UInt8) (n : Nat) :
    (a <<< (8 + n) ||| b.toNat <<< n) = (256 * a + b.toNat) <<< n := by
  have shifted : (a <<< 8) <<< n = a <<< (8 + n) := by
    simp [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]
  rw [← shifted, ← Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (show b.toNat < 2 ^ 8 from b.toNat_lt_size)]
  rw [show a <<< 8 = 256 * a by rw [Nat.shiftLeft_eq]; exact Nat.mul_comm _ _]

private theorem pack_big64 (a b c d e f g h : UInt8) :
    (EthLib.Cryptography.Hash.Sha512.big64 a b c d e f g h).toBitVec =
      BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofBE [a, b, c, d, e, f, g, h]) := by
  apply BitVec.toNat_inj.mp
  rw [EthLib.Base.ByteOrder.ofBE_eq_foldl]
  simp only [EthLib.Cryptography.Hash.Sha512.big64, UInt64.toBitVec_or, BitVec.toNat_or,
    BitVec.toNat_ofNat, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  rw [shift_byte a 56 (by decide), shift_byte b 48 (by decide), shift_byte c 40 (by decide),
    shift_byte d 32 (by decide), shift_byte e 24 (by decide), shift_byte f 16 (by decide),
    shift_byte g 8 (by decide)]
  change ((((((a.toNat <<< 56 ||| b.toNat <<< 48) ||| c.toNat <<< 40) ||| d.toNat <<< 32) |||
    e.toNat <<< 24) ||| f.toNat <<< 16) ||| g.toNat <<< 8) ||| h.toNat = _
  rw [join_byte _ b 48, join_byte _ c 40, join_byte _ d 32, join_byte _ e 24,
    join_byte _ f 16, join_byte _ g 8]
  change (_ <<< (8 + 0) ||| h.toNat <<< 0) = _
  rw [join_byte _ h 0, Nat.shiftLeft_zero]
  have aBound : a.toNat < 256 := a.toNat_lt_size
  have bBound : b.toNat < 256 := b.toNat_lt_size
  have cBound : c.toNat < 256 := c.toNat_lt_size
  have dBound : d.toNat < 256 := d.toNat_lt_size
  have eBound : e.toNat < 256 := e.toNat_lt_size
  have fBound : f.toNat < 256 := f.toNat_lt_size
  have gBound : g.toNat < 256 := g.toNat_lt_size
  have hBound : h.toNat < 256 := h.toNat_lt_size
  symm
  apply Nat.mod_eq_of_lt
  omega

private def blockOctet (bytes : ByteArray) (start : Nat) (i : Fin 16)
    (whole : start + EthLib.Cryptography.Hash.Sha512.BLOCK_SIZE_BYTES ≤ bytes.size) (j : Fin 8) : UInt8 :=
  bytes[start + 8 * i.val + j.val]'(by
    unfold EthLib.Cryptography.Hash.Sha512.BLOCK_SIZE_BYTES at whole
    omega)

private def blockWord (bytes : ByteArray) (start : Nat)
    (whole : start + EthLib.Cryptography.Hash.Sha512.BLOCK_SIZE_BYTES ≤ bytes.size) (i : Fin 16) : UInt64 :=
  let adj := blockOctet bytes start i whole
  EthLib.Cryptography.Hash.Sha512.big64 (adj 0) (adj 1) (adj 2) (adj 3)
    (adj 4) (adj 5) (adj 6) (adj 7)

private theorem big64_at (bytes : ByteArray) (start : Nat)
    (whole : start + EthLib.Cryptography.Hash.Sha512.BLOCK_SIZE_BYTES ≤ bytes.size) (i : Fin 16) :
    blockWord bytes start whole i =
      UInt64.ofBitVec ((messageSchedule (Crypto.Reference.SHA512Digest.blockAt bytes.data start))[i.val]!) := by
  rw [first_schedule_words _ _ i.isLt]
  apply UInt64.toBitVec_inj.mp
  unfold blockWord
  rw [pack_big64]
  simp only [Crypto.Reference.SHA512Digest.blockAt, Vector.getElem_ofFn]
  congr 2
  have same (j : Fin 8) :
      blockOctet bytes start i whole j = bytes.data[start + 8 * i.val + j.val]! := by
    unfold blockOctet
    rw [getElem!_pos bytes.data _ (by
      unfold EthLib.Cryptography.Hash.Sha512.BLOCK_SIZE_BYTES at whole
      exact show start + 8 * i.val + j.val < bytes.size by omega)]
    rfl
  rw [same 0, same 1, same 2, same 3, same 4, same 5, same 6, same 7]
  rfl

attribute [local irreducible] messageSchedule

private def firstWindow (words : Fin 16 → UInt64) : Window :=
  ⟨words 0, words 1, words 2, words 3, words 4, words 5, words 6, words 7,
    words 8, words 9, words 10, words 11, words 12, words 13, words 14, words 15⟩

private theorem initial_window (bytes : ByteArray) (start : Nat)
    (whole : start + EthLib.Cryptography.Hash.Sha512.BLOCK_SIZE_BYTES ≤ bytes.size) :
    EthLib.Cryptography.Hash.Sha512.Window.ofBlock bytes start whole =
      window (fun i => (messageSchedule (Crypto.Reference.SHA512Digest.blockAt bytes.data start))[i]!) 0 := by
  exact congrArg firstWindow (funext (big64_at bytes start whole))

private theorem runRounds_append (words : Nat → Word) (start m n : Nat) (s : State) :
    runRounds words start (m + n) s =
      runRounds words (start + m) n (runRounds words start m s) := by
  simp only [runRounds, ← List.range'_append_1, List.foldl_append]

set_option maxHeartbeats 2000000 in
theorem compress_agrees (s : State) (bytes : ByteArray) (start : Nat)
    (whole : start + EthLib.Cryptography.Hash.Sha512.BLOCK_SIZE_BYTES ≤ bytes.size) :
    EthLib.Cryptography.Hash.Sha512.compress (toEthLib s) bytes start whole =
      toEthLib (compress (Crypto.Reference.SHA512Digest.blockAt bytes.data start) s) := by
  unfold EthLib.Cryptography.Hash.Sha512.compress
  simp only [initial_window]
  rw [next_agrees _ 0 (by decide), next_agrees _ 16 (by decide),
    next_agrees _ 32 (by decide), next_agrees _ 48 (by decide)]
  simp only [rounds_agree]
  let block := Crypto.Reference.SHA512Digest.blockAt bytes.data start
  let words := fun i : Nat => (messageSchedule block)[i]!
  have parts :
      runRounds words 0 80 s =
        runRounds words 64 16 (runRounds words 48 16 (runRounds words 32 16
          (runRounds words 16 16 (runRounds words 0 16 s)))) := by
    rw [show 80 = 64 + 16 from rfl, runRounds_append, show 64 = 48 + 16 from rfl,
      runRounds_append words 0 48 16, show 48 = 32 + 16 from rfl, runRounds_append words 0 32 16,
      show 32 = 16 + 16 from rfl, runRounds_append words 0 16 16]
  have fold : (List.finRange 80).foldl
      (fun state i => round (words i.val) (roundConstant i) state) s = runRounds words 0 80 s := by
    rfl
  rw [← fold] at parts
  unfold compress
  change _ = toEthLib (s.addWords ((List.finRange 80).foldl
    (fun state i => round (words i.val) (roundConstant i) state) s))
  rw [parts]
  simp only [Nat.reduceAdd, toEthLib, State.addWords, toUInt64_add]
  congr 1 <;> exact UInt64.add_comm _ _

private abbrev blockSize := EthLib.Cryptography.Hash.Sha512.BLOCK_SIZE_BYTES

private theorem consumes_first {bytes start count : Nat}
    (whole : start + blockSize * (count + 1) ≤ bytes) : start + blockSize ≤ bytes := by
  rw [Nat.mul_succ] at whole
  omega

private theorem consumes_rest {bytes start count : Nat}
    (whole : start + blockSize * (count + 1) ≤ bytes) : start + blockSize + blockSize * count ≤ bytes := by
  rw [Nat.mul_succ] at whole
  omega

set_option maxRecDepth 65536 in
private theorem chain_successor (bytes : ByteArray) (count start : Nat)
    (whole : start + blockSize * (count + 1) ≤ bytes.size) (s : EthLib.Cryptography.Hash.Sha512.State) :
    EthLib.Cryptography.Hash.Sha512.chain bytes (count + 1) start whole s =
      EthLib.Cryptography.Hash.Sha512.chain bytes count (start + blockSize) (consumes_rest whole)
        (EthLib.Cryptography.Hash.Sha512.compress s bytes start (consumes_first whole)) := by
  exact EthLib.Cryptography.Hash.Sha512.chain.eq_def bytes (count + 1) start whole s

private theorem fold_successor (bytes : ByteArray) (count start : Nat) (s : State) :
    compressBlocks s ((List.range' start (count + 1)).map
      fun i => Crypto.Reference.SHA512Digest.blockAt bytes.data (128 * i)) =
    compressBlocks (compress (Crypto.Reference.SHA512Digest.blockAt bytes.data (128 * start)) s)
      ((List.range' (start + 1) count).map
        fun i => Crypto.Reference.SHA512Digest.blockAt bytes.data (128 * i)) := by
  simp only [List.range'_succ, List.map_cons, compressBlocks, List.foldl_cons]

private theorem moved_offset (start : Nat) : 128 * start + blockSize = 128 * (start + 1) := by
  rw [Nat.mul_succ]
  rfl

private theorem chain_move (bytes : ByteArray) (count source dest : Nat) (position : source = dest)
    (before : source + blockSize * count ≤ bytes.size) (after : dest + blockSize * count ≤ bytes.size)
    (s : EthLib.Cryptography.Hash.Sha512.State) :
    EthLib.Cryptography.Hash.Sha512.chain bytes count source before s =
      EthLib.Cryptography.Hash.Sha512.chain bytes count dest after s := by
  subst dest
  rfl

theorem chain_agrees (bytes : ByteArray) (count start : Nat)
    (whole : 128 * start + 128 * count ≤ bytes.size) (s : State) :
    EthLib.Cryptography.Hash.Sha512.chain bytes count (128 * start) whole (toEthLib s) =
      toEthLib (compressBlocks s ((List.range' start count).map
        fun i => Crypto.Reference.SHA512Digest.blockAt bytes.data (128 * i))) := by
  induction count generalizing start s with
  | zero => rfl
  | succ count ih =>
    have moved := moved_offset start
    have rest : 128 * (start + 1) + 128 * count ≤ bytes.size :=
      by rw [← moved]; exact consumes_rest whole
    let localBlock := Crypto.Reference.SHA512Digest.blockAt bytes.data (128 * start)
    let localNext := compress localBlock s
    have one : EthLib.Cryptography.Hash.Sha512.compress (toEthLib s) bytes (128 * start)
        (consumes_first whole) = toEthLib localNext := compress_agrees _ _ _ _
    have chain := chain_successor bytes count (128 * start) whole (toEthLib s)
    have step := congrArg (EthLib.Cryptography.Hash.Sha512.chain bytes count _
      (consumes_rest whole)) one
    exact chain.trans (step.trans ((chain_move bytes count _ _ moved (consumes_rest whole) rest _).trans
      ((ih (start + 1) rest localNext).trans (congrArg toEthLib (fold_successor bytes count start s)).symm)))

def ethLibBlocks (s : State) (count : Nat) (data : Vector UInt8 (128 * count)) : State :=
  fromEthLib (EthLib.Cryptography.Hash.Sha512.chain ⟨data.toArray⟩ count 0
    (by change 0 + 128 * count ≤ data.toArray.size; simp) (toEthLib s))

theorem ethLibBlocks_agrees (s : State) (count : Nat) (data : Vector UInt8 (128 * count)) :
    ethLibBlocks s count data = (sha512Blocks s data.toArray count).2 := by
  unfold ethLibBlocks
  have eq := chain_agrees (⟨data.toArray⟩ : ByteArray) count 0 (by simp [ByteArray.size]) s
  simp only [Nat.mul_zero, ← List.range_eq_range'] at eq
  rw [eq, fromEthLib_toEthLib]
  rfl

end Crypto.Reference.SHA512Blocks
