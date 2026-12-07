import Proofs.SHA512Blocks.MemoryEncoding

namespace Crypto.SHA512Blocks

open Crypto.ChaCha20 (readBytes)
open Crypto.Reference.SHA512Block (State Word)
open Crypto.Reference.SHA512Blocks (writeState)
open EthLib.Base.ByteOrder (ofLE toLE toLE_ofLE)

theorem read64_bytes (m : Arm64.Memory) (p : Word) :
    toLE 8 (m.read64 p).toNat = readBytes m p 8 := by
  have fit : ofLE (readBytes m p 8) < 2 ^ 64 :=
    EthLib.Base.ByteOrder.ofLE_lt (readBytes m p 8)
  have word := congrArg BitVec.toNat (read64_ofLE m p)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at word
  rw [← word, toLE_ofLE]

private theorem word_read64 (m : Arm64.Memory) (p : Word) (v : Word)
    (equal : m.read64 p = v) (i : Fin 8) :
    m.read8 (p + BitVec.ofNat 64 i.val) = (toLE 8 v.toNat)[i.val].toBitVec := by
  have bytes : toLE 8 v.toNat = readBytes m p 8 := equal ▸ read64_bytes m p
  rw [bytes]
  simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

private theorem encodedWordByte (state : State) (i : Fin 64) (word : Fin 8)
    (index : word.val = i.val / 8) (byte : Fin 8) (offset : byte.val = i.val % 8) :
    (writeState state)[i.val] = (toLE 8 (state.words.get word).toNat)[byte.val] := by
  let encode := fun j : Fin 64 => (toLE 8 state.words[j.val / 8]!.toNat)[j.val % 8]!
  have raw : (writeState state)[i.val] = encode i := Vector.getElem_ofFn i.isLt
  have useWord : state.words[i.val / 8]! = state.words.get word := by
    rw [← index, getElem!_pos state.words word.val word.isLt]
    rfl
  have useByte (v : Word) : (toLE 8 v.toNat)[i.val % 8]! = (toLE 8 v.toNat)[byte.val] := by
    rw [← offset, getElem!_pos (toLE 8 v.toNat) byte.val byte.isLt]
  exact raw.trans ((congrArg (fun v : Word => (toLE 8 v.toNat)[i.val % 8]!) useWord).trans
    (useByte (state.words.get word)))

theorem state_writeBytes (m : Arm64.Memory) (p : Word) (state : State)
    (words : ∀ i : Fin 8, m.read64 (p + BitVec.ofNat 64 (8 * i.val)) = state.words.get i)
    (i : Fin 64) :
    m.read8 (p + BitVec.ofNat 64 i.val) = (writeState state)[i.val].toBitVec := by
  let word : Fin 8 := ⟨i.val / 8, by have := i.isLt; omega⟩
  let byte : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have address : p + BitVec.ofNat 64 (8 * word.val) + BitVec.ofNat 64 byte.val =
      p + BitVec.ofNat 64 i.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    exact Nat.div_add_mod _ _
  have val := word_read64 m (p + BitVec.ofNat 64 (8 * word.val)) _ (words word) byte
  exact (congrArg m.read8 address).symm.trans
    (val.trans (congrArg UInt8.toBitVec (encodedWordByte state i word rfl byte rfl)).symm)

end Crypto.SHA512Blocks
