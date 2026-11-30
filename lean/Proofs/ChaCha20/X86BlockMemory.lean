import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.X86Finish

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView)
open EthLib.Cryptography.ChaCha20Poly1305 (State)

private theorem append_bytes (high : BitVec 32) (a b c d : BitVec 8) :
    high ++ a ++ b ++ c ++ d = high ++ (a ++ b ++ c ++ d) := by
  calc
    high ++ a ++ b ++ c ++ d = (high ++ a ++ b) ++ (c ++ d) := BitVec.append_assoc
    _ = (high ++ a) ++ (b ++ (c ++ d)) := BitVec.append_assoc
    _ = high ++ (a ++ (b ++ (c ++ d))) := BitVec.append_assoc
    _ = high ++ (a ++ b ++ (c ++ d)) := congrArg (high ++ ·) BitVec.append_assoc'
    _ = high ++ (a ++ b ++ c ++ d) := congrArg (high ++ ·) BitVec.append_assoc'

private theorem read64_pair (m : Arm64.Memory) (addr : Val) :
    m.read64 addr = m.read32 (addr + 4#64) ++ m.read32 addr := by
  simp only [Arm64.Memory.read64, Arm64.Memory.read32, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero]
  exact append_bytes _ _ _ _ _

private theorem lane_parts (a b c d : BitVec 32) (i : Lane) :
    lane ((d ++ c) ++ (b ++ a)) i =
      UInt32.ofBitVec (match i.val with | 0 => a | 1 => b | 2 => c | _ => d) := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    apply UInt32.toBitVec_inj.mp <;>
    simp only [lane, UInt32.toBitVec_ofBitVec, Fin.val_mk, Nat.reduceMul] <;> bv_kernel

private theorem byteVector_word (s : Cpu) (addr : Val) (i : Lane) :
    lane (s.readMem128 addr) i =
      UInt32.ofBitVec ((byteView s.mem).read32 (wordAddress addr i.val)) := by
  rw [readMem128_reference, lanePair, read64_pair, read64_pair, lane_parts]
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [wordAddress, BitVec.add_assoc]

private theorem nonce_pack (a b c d : BitVec 32) :
    d ++ (c ++ b) ++ a = (d ++ c) ++ (b ++ a) := by
  simp only [BitVec.append_assoc', BitVec.cast_eq]

private theorem nonce_word (s : Cpu) (i : Lane) :
    lane (nonceVector s) i =
      if i.val = 0 then UInt32.ofBitVec (blockCounter s)
      else UInt32.ofBitVec ((byteView s.mem).read32 (wordAddress (nonceAddress s) (i.val - 1))) := by
  rw [nonceVector, read64_pair, nonce_pack, lane_parts]
  rcases i with ⟨i, hi⟩
  interval_cases i <;> simp [wordAddress]

def inputRows (s : Cpu) (r : XmmReg) : BitVec 128 :=
  match r with
  | .x0 => constantVector
  | .x1 => s.readMem128 (keyAddress s)
  | .x2 => s.readMem128 (keyAddress s + 16#64)
  | .x3 => nonceVector s
  | _ => 0#128

private theorem checked_row (i : Slot) : row i = .x0 ∨ row i = .x1 ∨ row i = .x2 ∨ row i = .x3 := by
  have all : ∀ j : Slot, row j = .x0 ∨ row j = .x1 ∨ row j = .x2 ∨ row j = .x3 := by decide +kernel
  exact all i

set_option maxHeartbeats 3400000 in
theorem input_word (s : Cpu) (i : Slot) :
    lane (inputRows s (row i)) (Fin.ofNat 4 i.val) =
      (readInitialWords (byteView s.mem) (keyAddress s) (nonceAddress s) (blockCounter s))[i] := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [inputRows, row, byteVector_word, nonce_word, readInitialWords, wordAddress, BitVec.add_assoc,
      -readMem128_reference] <;> rfl

theorem initialized_words (s a : Cpu)
    (x0 : a.getXmm .x0 = constantVector) (x1 : a.getXmm .x1 = s.readMem128 (keyAddress s))
    (x2 : a.getXmm .x2 = s.readMem128 (keyAddress s + 16#64)) (x3 : a.getXmm .x3 = nonceVector s) :
    readWords a.xmm = readInitialWords (byteView s.mem) (keyAddress s) (nonceAddress s) (blockCounter s) := by
  apply Vector.ext
  intro i hi
  let k : Slot := ⟨i, hi⟩
  have read : a.xmm.get (row k) = inputRows s (row k) := by
    rcases checked_row k with e | e | e | e
    · rw [e]; exact x0
    · rw [e]; exact x1
    · rw [e]; exact x2
    · rw [e]; exact x3
  simp only [readWords, Vector.getElem_ofFn]
  change lane (a.xmm.get (row k)) _ = _
  rw [read]
  exact input_word s k

theorem fed_words (s : Cpu) :
    readWords (feedRows s) =
      Vector.zipWith (· + ·) (readWords s.xmm)
        (readInitialWords (byteView s.mem) (keyAddress s) (nonceAddress s) (blockCounter s)) := by
  apply Vector.ext
  intro i hi
  let k : Slot := ⟨i, hi⟩
  simp only [readWords, Vector.getElem_ofFn, Vector.getElem_zipWith]
  change lane ((feedRows s).get (row k)) (Fin.ofNat 4 i) =
    lane (s.xmm.get (row k)) (Fin.ofNat 4 i) + _
  have initial := input_word s k
  change lane (inputRows s (row k)) (Fin.ofNat 4 i) =
    (readInitialWords (byteView s.mem) (keyAddress s) (nonceAddress s) (blockCounter s))[i] at initial
  rw [← initial, ← lane_add]
  congr 1
  rcases checked_row k with e | e | e | e <;>
    simp [e, feedRows, inputRows, -readMem128_reference]

end Crypto.ChaCha20.X86_64
