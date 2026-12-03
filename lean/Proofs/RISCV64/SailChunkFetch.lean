import Models.RISCV64SailDecodeChunks
import Models.RISCV64SailRun
import Models.RISCV64SailBoard
import Proofs.Keccak256.InstructionBytes

/-! Live Sail fetch and decode for the chunked linked RV64 code images. -/
namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions
open Crypto.Keccak256 (byteLength CodeLoaded DecodedBytes)

private def chunkByte (chunk : Array UInt8) (i : Nat) : BitVec 8 :=
  chunk[i]!.toBitVec

private theorem loaded_chunk_half (m : Memory) (pc : Addr) (chunk : Array UInt8)
    (inside : 2 ≤ chunk.size)
    (bytes : ∀ j < chunk.size, m.read8 (pc + BitVec.ofNat 64 j) = chunkByte chunk j) :
    m.read16 pc = (chunkByte chunk 1).append (chunkByte chunk 0) := by
  unfold Arm64.Memory.read16
  rw [bytes 0 (by omega), bytes 1 (by omega)]
  rfl

private theorem loaded_chunk_word (m : Memory) (pc : Addr) (chunk : Array UInt8)
    (inside : 4 ≤ chunk.size)
    (bytes : ∀ j < chunk.size, m.read8 (pc + BitVec.ofNat 64 j) = chunkByte chunk j) :
    m.read32 pc = littleWord (chunkByte chunk) 0 := by
  unfold Arm64.Memory.read32 littleWord
  rw [bytes 0 (by omega), bytes 1 (by omega), bytes 2 (by omega), bytes 3 (by omega)]

/-- The certificate for a linked chunk determines the live fetched AST.
    For a compressed chunk, the two high bytes of a word fetch are irrelevant
    to decoding. Their RAM placement and executable grants still matter. -/
theorem decodeFetched_of_chunk {s : Machine} {m : Memory} {pc : Addr}
    {chunk : Array UInt8} {n : Nat} {ast : instruction}
    (bytes : ∀ j < chunk.size, m.read8 (pc + BitVec.ofNat 64 j) = chunkByte chunk j)
    (decoded : decodeResult s (chunkByte chunk) 0 chunk.size = some (n, .ok ast s)) :
    decodeFetched s (instructionBits m pc) = some (n, .ok ast s) := by
  by_cases fits : 2 ≤ chunk.size
  · have lo := loaded_chunk_half m pc chunk fits bytes
    change m.read16 pc = (chunkByte chunk 1 ++ chunkByte chunk 0) at lo
    let low := chunkByte chunk 1 ++ chunkByte chunk 0
    have tag : isRVC low = !(low.setWidth 2 == 3#2) := rfl
    by_cases long : low.setWidth 2 = 3#2
    · by_cases word : 4 ≤ chunk.size
      · have full := loaded_chunk_word m pc chunk word bytes
        have ok := decodeFetched_of_image
          (off := 0) (read := chunkByte chunk) (lo := lo) (full := full) decoded
        exact ok
      · have h : (chunkByte chunk 1 ++ chunkByte chunk 0).setWidth 2 = 3#2 := long
        simp [decodeResult, fits, word, h] at decoded
    · have h : (chunkByte chunk 1 ++ chunkByte chunk 0).setWidth 2 ≠ 3#2 := long
      simpa [decodeResult, fits, h, instructionBits, lo, tag, low, decodeFetched] using decoded
  · simp [decodeResult, fits] at decoded

/-- An instruction site in a chunked image gives both the chunk index and its
    live bytes. CodeLoaded constrains the actual memory read by Sail. -/
theorem DecodedBytes.live_chunk {α : Type} {decoder : Array UInt8 → Option α}
    {width : α → Nat} {chunks : List (Array UInt8)} {off : Nat} {op : α}
    (site : DecodedBytes decoder width chunks 0 off op)
    {m : Memory} {base : Addr}
    (loaded : CodeLoaded (fun a => UInt8.ofBitVec (m.read8 a)) base chunks) :
    site.before.length < chunks.length ∧ chunks[site.before.length]! = site.bytes ∧
      ∀ j < site.bytes.size,
        m.read8 ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) = chunkByte site.bytes j := by
  have part := site.partition
  have pos : off = byteLength site.before := by simpa using site.address
  have whole : byteLength chunks = off + site.bytes.size + byteLength site.after := by
    simpa [byteLength, pos, Nat.add_assoc] using congrArg byteLength part
  have length := congrArg List.length part
  have found := congrArg (fun xs : List (Array UInt8) => xs[site.before.length]!) part
  have inChunks : site.before.length < chunks.length := by simp at length; omega
  have inPartition : site.before.length < (site.before ++ site.bytes :: site.after).length := by simp
  change chunks[site.before.length]! = (site.before ++ site.bytes :: site.after)[site.before.length]! at found
  rw [getElem!_pos (site.before ++ site.bytes :: site.after) site.before.length inPartition,
    List.getElem_append_right (Nat.le_refl _)] at found
  simp at found
  refine ⟨inChunks, ?_, ?_⟩
  · simpa only [List.getElem!_eq_getElem?_getD] using found
  · intro j hj
    have inside : off + j < byteLength chunks := by omega
    have byte := loaded (off + j) inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have slice := congrArg (fun data : List UInt8 => data[j]!) site.extract
    simp only [Nat.sub_zero, ← site.size] at slice
    have inDrop : j < ((chunks.flatMap Array.toList).drop off).length := by
      rw [List.length_drop]
      change j < byteLength chunks - off
      omega
    have inTake : j < (((chunks.flatMap Array.toList).drop off).take site.bytes.size).length := by
      rw [List.length_take]
      omega
    change (((chunks.flatMap Array.toList).drop off).take site.bytes.size)[j]! =
      site.bytes.toList[j]! at slice
    have target : j < site.bytes.toList.length := by simpa using hj
    rw [getElem!_pos (((chunks.flatMap Array.toList).drop off).take site.bytes.size) j inTake,
      List.getElem_take, List.getElem_drop, getElem!_pos site.bytes.toList j target] at slice
    rw [getElem!_pos (chunks.flatMap Array.toList) (off + j) inside] at byte
    have matchByte := byte.trans slice
    simpa [chunkByte, getElem!_pos site.bytes j hj] using congrArg UInt8.toBitVec matchByte

theorem certified_chunk_fetched {α : Type} {project : Nat × instruction → Option α}
    {decoder : Array UInt8 → Option α} {width : α → Nat} {chunks : List (Array UInt8)}
    {base : Addr} {s : CPU} {m : Machine} {off : Nat} {op : α}
    (site : DecodedBytes decoder width chunks 0 off op)
    (loaded : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base chunks)
    (position : s.pc = base + BitVec.ofNat 64 off)
    (certificate : ChunkImageDecodeAt project decoder chunks m site.before.length) :
    ∃ n ast, decodeFetched m (instructionBits s.mem s.pc) = some (n, .ok ast m) ∧
      project (n, ast) = some op := by
  obtain ⟨_, chunk, bytes⟩ := DecodedBytes.live_chunk site loaded
  obtain ⟨n, ast, localOp, decoded, projected, legacy⟩ := certificate
  rw [chunk] at decoded legacy
  have same := Option.some.inj (legacy.symm.trans site.decoded)
  subst localOp
  refine ⟨n, ast, ?_, projected⟩
  rw [position]
  exact decodeFetched_of_chunk bytes decoded

/-- The chunk boundaries follow the encoded 16- or 32-bit length field. -/
def ChunkPacked (chunk : Array UInt8) : Prop :=
  chunk.size = if ((chunk[1]!.toBitVec).append (chunk[0]!.toBitVec)).setWidth 2 = 3#2 then 4 else 2

private theorem chunk_decoded_size {m : Machine} {chunk : Array UInt8} {n : Nat} {ast : instruction}
    (packed : ChunkPacked chunk)
    (decoded : decodeResult m (chunkByte chunk) 0 chunk.size = some (n, .ok ast m)) :
    n = chunk.size := by
  let low := chunkByte chunk 1 ++ chunkByte chunk 0
  change chunk.size = (if low.setWidth 2 = 3#2 then 4 else 2) at packed
  by_cases long : low.setWidth 2 = 3#2
  · have len : chunk.size = 4 := by simpa [long] using packed
    have calculated : (chunkByte chunk 1 ++ chunkByte chunk 0).setWidth 2 = 3#2 := long
    simp [decodeResult, len, calculated] at decoded ⊢
    exact decoded.1.symm
  · have len : chunk.size = 2 := by simpa [long] using packed
    have calculated : (chunkByte chunk 1 ++ chunkByte chunk 0).setWidth 2 ≠ 3#2 := long
    simp [decodeResult, len, calculated] at decoded ⊢
    exact decoded.1.symm

theorem certified_packed_chunk_fetched {α : Type} {project : Nat × instruction → Option α}
    {decoder : Array UInt8 → Option α} {width : α → Nat} {chunks : List (Array UInt8)}
    {base : Addr} {s : CPU} {m : Machine} {off : Nat} {op : α}
    (site : DecodedBytes decoder width chunks 0 off op)
    (loaded : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read8 a)) base chunks)
    (position : s.pc = base + BitVec.ofNat 64 off) (packed : ChunkPacked site.bytes)
    (certificate : ChunkImageDecodeAt project decoder chunks m site.before.length) :
    ∃ ast, decodeFetched m (instructionBits s.mem s.pc) = some (width op, .ok ast m) ∧
      project (width op, ast) = some op := by
  obtain ⟨_, chunk, bytes⟩ := DecodedBytes.live_chunk site loaded
  obtain ⟨n, ast, localOp, decoded, projected, legacy⟩ := certificate
  rw [chunk] at decoded legacy
  have same := Option.some.inj (legacy.symm.trans site.decoded)
  subst localOp
  have nSize := (chunk_decoded_size packed decoded).trans site.size
  subst n
  refine ⟨ast, ?_, projected⟩
  rw [position]
  exact decodeFetched_of_chunk bytes decoded

#print axioms certified_chunk_fetched
#print axioms certified_packed_chunk_fetched

end Crypto.RISCV64.SailPort
