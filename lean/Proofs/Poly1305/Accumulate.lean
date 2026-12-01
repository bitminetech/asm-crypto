import Proofs.Poly1305.Padding
import Proofs.Poly1305.BlockStep

namespace Crypto.Poly1305

private theorem littleEndian_list_lt (bytes : List UInt8) :
    bytes.foldr (fun b n => b.toNat + 256 * n) 0 < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons b tail ih =>
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 256]
    have byte := b.toNat_lt
    omega

theorem littleEndian_lt (bytes : ByteArray) : littleEndian bytes < 256 ^ bytes.size := by
  unfold littleEndian
  rw [← Array.foldr_toList]
  simpa only [Array.length_toList, ByteArray.size] using littleEndian_list_lt bytes.data.toList

theorem blockValue_lt (bytes : ByteArray) (i : Nat) : blockValue bytes i < radix ^ 2 := by
  let chunk := bytes.extract (16 * i) (16 * i + 16)
  have data := littleEndian_lt chunk
  have size : chunk.size ≤ 16 := by
    dsimp only [chunk]
    rw [ByteArray.size_extract]
    omega
  have maximum := Nat.pow_le_pow_right (by decide : 0 < (256 : Nat)) size
  have packed : (256 : Nat) ^ 16 = radix ^ 2 := by decide
  exact data.trans_le (packed ▸ maximum)

def messageChunks (bytes : ByteArray) : List Nat := (List.range ((bytes.size + 15) / 16)).map (blockValue bytes)

def nativeAbsorb (r0 r1 h : Nat) (chunks : List Nat) (pad : Bool) : Nat :=
  chunks.foldl (fun acc chunk => foldedStep r0 r1 acc chunk pad) h

theorem nativeAbsorb_refines (r0 r1 h : Nat) (chunks : List Nat) (pad : Bool)
    (clamped : r1 % 4 = 0) : nativeAbsorb r0 r1 h chunks pad % modulus =
      absorb (r0 + radix * r1) h (chunks.map fun m => m + if pad then radix ^ 2 else 0) % modulus := by
  induction chunks generalizing h with
  | nil => rfl
  | cons chunk tail ih =>
    change nativeAbsorb r0 r1 (foldedStep r0 r1 h chunk pad) tail pad % modulus =
      absorb (r0 + radix * r1) (absorbStep (r0 + radix * r1) h (chunk + if pad then radix ^ 2 else 0))
        (tail.map fun m => m + if pad then radix ^ 2 else 0) % modulus
    rw [ih]
    apply absorb_congr
    rw [foldedStep_reference r0 r1 h chunk pad clamped, absorbStep, Nat.mod_mod]

theorem nativeAbsorb_bound (r0 r1 h : Nat) (chunks : List Nat) (pad : Bool)
    (hBound : h < 4 * radix ^ 2 + radix) (lo : r0 < 2 ^ 60) (hi : r1 < 2 ^ 60)
    (chunksFit : ∀ m ∈ chunks, m < radix ^ 2) : nativeAbsorb r0 r1 h chunks pad < 4 * radix ^ 2 + radix := by
  induction chunks generalizing h with
  | nil => exact hBound
  | cons chunk tail ih =>
    change nativeAbsorb r0 r1 (foldedStep r0 r1 h chunk pad) tail pad < _
    exact ih _ (foldedStep_bound r0 r1 h chunk pad hBound (chunksFit _ (by simp)) lo hi)
      (fun m hit => chunksFit m (by simp [hit]))

theorem messageChunks_fit (bytes : ByteArray) (m : Nat) (hit : m ∈ messageChunks bytes) : m < radix ^ 2 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hit
  exact blockValue_lt bytes i

theorem nativeBlocks_refines (r0 r1 h : Nat) (bytes : ByteArray) (pad : Bool) (clamped : r1 % 4 = 0) :
    nativeAbsorb r0 r1 h (messageChunks bytes) pad % modulus =
      absorb (r0 + radix * r1) h (paddedBlocks bytes pad) % modulus := by
  have blocks (m : Nat) : m + (if pad then radix ^ 2 else 0) = m + (if pad then 2 ^ 128 else 0) := by
    cases pad <;> rfl
  rw [nativeAbsorb_refines r0 r1 h _ pad clamped]
  simp only [messageChunks, paddedBlocks, List.map_map, blocks]
  rfl

theorem aead_native_accumulator (r0 r1 : Nat) (aad ciphertext : ByteArray) (clamped : r1 % 4 = 0) :
    let aadState := nativeAbsorb r0 r1 0 (messageChunks aad) true
    let ciphertextState := nativeAbsorb r0 r1 aadState (messageChunks ciphertext) true
    nativeAbsorb r0 r1 ciphertextState (messageChunks (aeadLengthBlock aad ciphertext)) true % modulus =
      EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator (r0 + radix * r1)
        (EthLib.Cryptography.ChaCha20Poly1305.macData aad ciphertext) % modulus := by
  have length : (aeadLengthBlock aad ciphertext).size = 16 := by
    simp [aeadLengthBlock, EthLib.Base.packBytes]
  have pad : EthLib.Cryptography.ChaCha20Poly1305.pad16 (aeadLengthBlock aad ciphertext) = ByteArray.empty := by
    unfold EthLib.Cryptography.ChaCha20Poly1305.pad16
    rw [length]
    rfl
  have lastBlock := paddedBlocks_pad16 (aeadLengthBlock aad ciphertext)
  rw [pad, ByteArray.append_empty] at lastBlock
  dsimp only
  rw [← absorb_rfc, aead_mac_blocks, ← lastBlock, absorb_append, absorb_append, nativeBlocks_refines _ _ _ _ _ clamped]
  apply absorb_congr
  rw [nativeBlocks_refines _ _ _ _ _ clamped]
  apply absorb_congr
  exact nativeBlocks_refines _ _ _ _ _ clamped

private theorem digits_from (bytes : List UInt8) (init : Nat) :
    bytes.foldr (fun b n => b.toNat + 256 * n) init =
      bytes.foldr (fun b n => b.toNat + 256 * n) 0 + 256 ^ bytes.length * init := by
  induction bytes with
  | nil => simp
  | cons b tail ih =>
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ, ih]
    ring

theorem littleEndian_append (left right : ByteArray) :
    littleEndian (left ++ right) = littleEndian left + 256 ^ left.size * littleEndian right := by
  unfold littleEndian
  simp only [ByteArray.data_append, ← Array.foldr_toList, Array.toList_append, List.foldr_append]
  rw [digits_from]
  simp only [Array.length_toList, ByteArray.size]

def macTail (tail : ByteArray) : ByteArray := tail ++ ⟨#[1]⟩ ++ zeros (15 - tail.size)

theorem macTail_size (tail : ByteArray) (short : tail.size < 16) : (macTail tail).size = 16 := by
  simp only [macTail, ByteArray.size_append]
  change tail.size + 1 + (Array.replicate (15 - tail.size) (0 : UInt8)).size = 16
  rw [Array.size_replicate]
  omega

theorem macTail_value (tail : ByteArray) : littleEndian (macTail tail) = littleEndian tail + 256 ^ tail.size := by
  rw [macTail, littleEndian_append_zeros, littleEndian_append]
  have one : littleEndian ⟨#[1]⟩ = 1 := by decide
  rw [one, Nat.mul_one]

def macAccumulator (r0 r1 : Nat) (bytes : ByteArray) : Nat :=
  let stop := bytes.size / 16 * 16
  let full := bytes.extract 0 stop
  let tail := bytes.extract stop bytes.size
  let initial := nativeAbsorb r0 r1 0 (messageChunks full) true
  if tail.size = 0 then initial else foldedStep r0 r1 initial (littleEndian (macTail tail)) false

theorem macAccumulator_reference (r0 r1 : Nat) (bytes : ByteArray) (clamped : r1 % 4 = 0) :
    macAccumulator r0 r1 bytes % modulus =
      EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator (r0 + radix * r1) bytes := by
  let n := bytes.size / 16 * 16
  let first := bytes.extract 0 n
  let last := bytes.extract n bytes.size
  have fit : n ≤ bytes.size := Nat.div_mul_le_self _ _
  have firstSize : first.size = n := by
    dsimp [first]
    rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.sub_zero]
  have lastSize : last.size = bytes.size % 16 := by
    dsimp [last, n]
    rw [ByteArray.size_extract, Nat.min_self]
    exact (Nat.mod_eq_sub_div_mul).symm
  have tailShort : last.size < 16 := by rw [lastSize]; omega
  have aligned : first.size % 16 = 0 := by
    rw [firstSize]
    simp [n]
  have join : bytes = first ++ last := by
    have eq := ByteArray.extract_eq_extract_append_extract (a := bytes) (i := 0) (k := bytes.size) n (by omega) fit
    rw [ByteArray.extract_zero_size] at eq
    exact eq
  have padding : EthLib.Cryptography.ChaCha20Poly1305.pad16 first = ByteArray.empty := by
    unfold EthLib.Cryptography.ChaCha20Poly1305.pad16
    rw [aligned]
    rfl
  have fullBlocks := paddedBlocks_pad16 first
  rw [padding, ByteArray.append_empty] at fullBlocks
  rw [← absorb_rfc]
  conv_rhs => rw [join, rfcBlocks_append_aligned _ _ aligned, absorb_append]
  have residue := nativeBlocks_refines r0 r1 0 first true clamped
  rw [fullBlocks] at residue
  have firstCanonical : absorb (r0 + radix * r1) 0 (rfcBlocks first) < modulus := by
    rw [absorb_rfc]
    exact EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator_lt _ _
  rw [Nat.mod_eq_of_lt firstCanonical] at residue
  change (if last.size = 0 then _ else _) % modulus = _
  by_cases empty : last.size = 0
  · have noBlocks : rfcBlocks last = [] := by simp [rfcBlocks, empty]
    rw [if_pos empty, residue, noBlocks]
    rfl
  · have oneBlock : rfcBlocks last = [littleEndian last + 256 ^ last.size] := by
      have count : (last.size + 15) / 16 = 1 := by omega
      have piece : last.extract 0 16 = last := by
        simpa only [max_eq_left (by omega : last.size ≤ 16)] using (ByteArray.extract_zero_max_size (a := last) (i := 16))
      unfold rfcBlocks rfcBlock blockValue
      rw [count]
      change [littleEndian (last.extract 0 16) + 256 ^ (last.extract 0 16).size] = _
      rw [piece]
    rw [if_neg empty, foldedStep_reference _ _ _ _ _ clamped, macTail_value, oneBlock]
    simp only [Bool.false_eq_true, if_false, Nat.add_zero]
    change absorbStep (r0 + radix * r1) _ _ = absorbStep (r0 + radix * r1) _ _
    apply absorbStep_congr
    rw [residue, Nat.mod_eq_of_lt firstCanonical]

end Crypto.Poly1305
