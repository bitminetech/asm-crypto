import Proofs.AES128CTR.Sbox
import Models.AES128CTRImage
import Mathlib.Tactic.IntervalCases
import Proofs.ChaCha20.KernelBV

namespace Crypto.AES128CTR

open Crypto.Reference (AES128Key aes128Expand)
open EthLib.Cryptography.Aes (Word nextWord rotWord subWord rcon xorWord)

def wordBytes (word : BitVec 32) : Word :=
  Vector.ofFn fun i => UInt8.ofBitVec (word.extractLsb' (8 * i.val) 8)

def subWord32 (word : BitVec 32) : BitVec 32 :=
  let b0 := laneByte (substitute (bytePlanes (UInt8.ofBitVec (word.extractLsb' 0 8))))
  let b1 := laneByte (substitute (bytePlanes (UInt8.ofBitVec (word.extractLsb' 8 8))))
  let b2 := laneByte (substitute (bytePlanes (UInt8.ofBitVec (word.extractLsb' 16 8))))
  let b3 := laneByte (substitute (bytePlanes (UInt8.ofBitVec (word.extractLsb' 24 8))))
  b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec

theorem wordBytes_subWord32 (word : BitVec 32) :
    wordBytes (subWord32 word) = subWord (wordBytes word) := by
  apply Vector.ext
  intro i hi
  interval_cases i <;>
    simp only [wordBytes, Vector.getElem_ofFn, subWord, Vector.getElem_map, subWord32,
      byte_substitute] <;>
    apply UInt8.toBitVec_inj.mp <;> bv_kernel

theorem wordBytes_xor (a b : BitVec 32) : wordBytes (a ^^^ b) = xorWord (wordBytes a) (wordBytes b) := by
  apply Vector.ext
  intro i hi
  apply UInt8.toBitVec_inj.mp
  simp only [wordBytes, xorWord, EthLib.Base.xorBytes, Vector.getElem_ofFn, Vector.getElem_zipWith,
    UInt8.toBitVec_ofBitVec, UInt8.toBitVec_xor, BitVec.extractLsb'_xor]

theorem wordBytes_rotate (word : BitVec 32) :
    wordBytes (word.rotateRight 8) = rotWord (wordBytes word) := by
  apply Vector.ext
  intro i hi
  interval_cases i <;>
    simp only [wordBytes, Vector.getElem_ofFn, rotWord, Vector.getElem_mk] <;>
    apply UInt8.toBitVec_inj.mp <;> bv_kernel

def scheduleWord (index : Nat) (prev back : BitVec 32) (constant : UInt8) : BitVec 32 :=
  back ^^^ if index % 4 = 0 then subWord32 (prev.rotateRight 8) ^^^ constant.toBitVec.zeroExtend 32 else prev

theorem wordBytes_rcon (j : Nat) :
    wordBytes ((Nat.repeat EthLib.Cryptography.Aes.xtimes (j - 1) 1).toBitVec.zeroExtend 32) = rcon j := by
  apply Vector.ext
  intro i hi
  interval_cases i <;>
    simp only [wordBytes, Vector.getElem_ofFn, rcon, Vector.getElem_mk] <;>
    apply UInt8.toBitVec_inj.mp
  · bv_kernel
  all_goals change _ = 0#8 <;> bv_kernel

theorem scheduleWord_ref (index : Nat) (prev back : BitVec 32) :
    wordBytes (scheduleWord index prev back
      (Nat.repeat EthLib.Cryptography.Aes.xtimes (index / 4 - 1) 1)) =
        nextWord 4 index (wordBytes prev) (wordBytes back) := by
  by_cases rotate : index % 4 = 0
  · simp only [scheduleWord, nextWord, if_pos rotate, wordBytes_xor, wordBytes_subWord32,
      wordBytes_rotate, wordBytes_rcon]
  · simp [scheduleWord, nextWord, rotate, wordBytes_xor]

/-- The native key expansion reads one Rcon byte per group of four words. -/
theorem roundConstant_bound (round : Fin 10) :
    ARM64.literals[72 + round.val]? = some (Nat.repeat EthLib.Cryptography.Aes.xtimes round.val 1) ∧
    X86_64.literals[136 + round.val]? = some (Nat.repeat EthLib.Cryptography.Aes.xtimes round.val 1) ∧
    RISCV64.literals[round.val]? = some (Nat.repeat EthLib.Cryptography.Aes.xtimes round.val 1) := by
  fin_cases round <;> decide +kernel

def packWord (bytes : Word) : BitVec 32 :=
  bytes[3].toBitVec ++ bytes[2].toBitVec ++ bytes[1].toBitVec ++ bytes[0].toBitVec

theorem wordBytes_packWord (bytes : Word) : wordBytes (packWord bytes) = bytes := by
  apply Vector.ext
  intro i hi
  interval_cases i <;>
    simp only [wordBytes, Vector.getElem_ofFn, packWord] <;>
    apply UInt8.toBitVec_inj.mp
  all_goals
    generalize bytes[0].toBitVec = b0
    generalize bytes[1].toBitVec = b1
    generalize bytes[2].toBitVec = b2
    generalize bytes[3].toBitVec = b3
    bv_kernel

def initialWords (key : AES128Key) : Array (BitVec 32) :=
  Array.ofFn fun i : Fin 4 =>
    packWord (Vector.ofFn fun j : Fin 4 => key[4 * i.val + j.val]'(by change _ < 16; omega))

def expandWords (key : AES128Key) : Array (BitVec 32) :=
  (List.range' 4 40).foldl (fun words i =>
    words.push (scheduleWord i (words.getD (i - 1) 0) (words.getD (i - 4) 0)
      (Nat.repeat EthLib.Cryptography.Aes.xtimes (i / 4 - 1) 1))) (initialWords key)

private theorem getD_wordBytes (words : Array (BitVec 32)) (i : Nat) :
    wordBytes (words.getD i 0) = (words.map wordBytes).getD i default := by
  by_cases h : i < words.size
  · simp [Array.getD, h]
  · simp [Array.getD, h]
    rfl

private theorem expandWords_map (indices : List Nat) (words : Array (BitVec 32))
    (bytes : Array Word) (same : words.map wordBytes = bytes) :
    (indices.foldl (fun w i => w.push (scheduleWord i (w.getD (i - 1) 0) (w.getD (i - 4) 0)
      (Nat.repeat EthLib.Cryptography.Aes.xtimes (i / 4 - 1) 1))) words).map wordBytes =
      indices.foldl (fun w i => w.push (nextWord 4 i (w.getD (i - 1) default) (w.getD (i - 4) default)))
        bytes := by
  induction indices generalizing words bytes with
  | nil => exact same
  | cons i tail ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [Array.map_push, scheduleWord_ref, ← same]
    congr 1
    simp only [getD_wordBytes]

theorem expandWords_ref (key : AES128Key) :
    Vector.ofFn (fun i : Fin 44 => wordBytes ((expandWords key).getD i.val 0)) = aes128Expand key := by
  unfold aes128Expand EthLib.Cryptography.Aes.keyExpansion expandWords
  let bytes := Array.ofFn fun i : Fin 4 =>
    Vector.ofFn fun j : Fin 4 => key[4 * i.val + j.val]'(by change _ < 16; omega)
  have same : (initialWords key).map wordBytes = bytes := by
    rw [initialWords, Array.map_ofFn]
    apply congrArg (Array.ofFn (n := 4))
    funext i
    apply wordBytes_packWord
  have fold := expandWords_map (List.range' 4 40) (initialWords key) bytes same
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  change _ = ((List.range' 4 40).foldl _ bytes).getD i default
  rw [← fold]
  apply getD_wordBytes

end Crypto.AES128CTR
