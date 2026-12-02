import Proofs.AES128CTR.KeySchedule

namespace Crypto.AES128CTR

open Crypto.Reference (AES128Key)

def expandWordsPrefix (key : AES128Key) (n : Nat) : Array (BitVec 32) :=
  (List.range' 4 n).foldl (fun words i =>
    words.push (scheduleWord i (words.getD (i - 1) 0) (words.getD (i - 4) 0)
      (Nat.repeat EthLib.Cryptography.Aes.xtimes (i / 4 - 1) 1))) (initialWords key)

theorem expandWordsPrefix_succ (key : AES128Key) (n : Nat) :
    let words := expandWordsPrefix key n
    expandWordsPrefix key (n + 1) = words.push (scheduleWord (4 + n)
      (words.getD (4 + n - 1) 0) (words.getD (4 + n - 4) 0)
      (Nat.repeat EthLib.Cryptography.Aes.xtimes ((4 + n) / 4 - 1) 1)) := by
  simp only [expandWordsPrefix, List.range'_concat, Nat.one_mul, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem expandWordsPrefix_size (key : AES128Key) (n : Nat) : (expandWordsPrefix key n).size = 4 + n := by
  induction n with
  | zero => simp [expandWordsPrefix, initialWords]
  | succ n ih => rw [expandWordsPrefix_succ, Array.size_push, ih, Nat.add_assoc]

theorem expandWordsPrefix_previous (key : AES128Key) (n j : Nat) (previous : j < 4 + n) :
    (expandWordsPrefix key (n + 1)).getD j 0 = (expandWordsPrefix key n).getD j 0 := by
  rw [expandWordsPrefix_succ]
  have old : j < (expandWordsPrefix key n).size := by rwa [expandWordsPrefix_size]
  have added (value : BitVec 32) : j < ((expandWordsPrefix key n).push value).size := by
    rw [Array.size_push]
    omega
  simp only [Array.getD, dif_pos old, dif_pos (added _)]
  exact Array.getElem_push_lt old

theorem expandWordsPrefix_last (key : AES128Key) (n : Nat) :
    let words := expandWordsPrefix key n
    (expandWordsPrefix key (n + 1)).getD (4 + n) 0 = scheduleWord (4 + n)
      (words.getD (4 + n - 1) 0) (words.getD (4 + n - 4) 0)
      (Nat.repeat EthLib.Cryptography.Aes.xtimes ((4 + n) / 4 - 1) 1) := by
  dsimp only
  rw [expandWordsPrefix_succ, ← expandWordsPrefix_size key n]
  simp [Array.getD]

end Crypto.AES128CTR
