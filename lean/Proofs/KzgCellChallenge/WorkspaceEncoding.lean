import Proofs.KzgCellChallenge.Request

namespace Crypto.Kzg.CellChallenge

open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList appended_bytes)
open EthLib.Cryptography.Kzg (Bytes48)

def ByteSpan (mem : Arm64.Memory) (base : Address) (bytes : ByteArray) : Prop :=
  ∀ i : Fin bytes.size, mem.read8 (base + BitVec.ofNat 64 i.val) = bytes[i.val]!.toBitVec

theorem ByteSpan.append {mem : Arm64.Memory} {base : Address} {left right : ByteArray}
    (front : ByteSpan mem base left)
    (suffix : ByteSpan mem (base + BitVec.ofNat 64 left.size) right) :
    ByteSpan mem base (left ++ right) :=
  appended_bytes _ _ _ _ front suffix

theorem folded_bytes {α : Type} {mem : Arm64.Memory} {base : Address}
    (encode : α → ByteArray) (width : Nat) (sized : ∀ row, (encode row).size = width)
    (rows : List α) (initial : ByteArray) (start : ByteSpan mem base initial)
    (data : ∀ i : Fin rows.length,
      ByteSpan mem (base + BitVec.ofNat 64 (initial.size + width * i.val)) (encode rows[i])) :
    ByteSpan mem base (rows.foldl (fun acc row => acc ++ encode row) initial) := by
  induction rows generalizing initial with
  | nil => exact start
  | cons first rest ih =>
    simp only [List.foldl_cons]
    apply ih (initial ++ encode first)
    · have atFirst := data 0
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] using start.append atFirst
    · intro i
      have next := data ⟨i.val + 1, by simpa only [List.length_cons] using Nat.succ_lt_succ i.isLt⟩
      simp only [List.getElem_cons_succ] at next
      simpa only [ByteArray.size_append, sized, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next

structure TranscriptOutput (mem : Arm64.Memory) (work : Address) (args : Inputs) : Prop where
  size : mem.read64 work = BitVec.ofNat 64 (inputExtent args.commitments.size args.entries.size)
  offset : mem.read64 (work + 8#64) = 24#64
  count : mem.read64 (work + 16#64) = BitVec.ofNat 64 (48 + 48 * args.commitments.size + 2112 * args.entries.size)
  header : ByteSpan mem (work + 24#64) (header args.commitments.size args.entries.size)
  commitments : ∀ i : Fin args.commitments.size,
    ByteSpan mem (work + BitVec.ofNat 64 (72 + 48 * i.val)) ⟨args.commitments[i].toArray⟩
  entries : ∀ i : Fin args.entries.size,
    ByteSpan mem (work + BitVec.ofNat 64 (72 + 48 * args.commitments.size + 2112 * i.val))
      (encodeEntry args.entries[i])

private theorem commitments_width (rows : List Bytes48) (initial : ByteArray) :
    (rows.foldl (fun acc bytes => acc ++ ⟨bytes.toArray⟩) initial).size = initial.size + 48 * rows.length := by
  induction rows generalizing initial with
  | nil => simp
  | cons first rest ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, List.length_cons, Nat.mul_succ]
    have width : (⟨first.toArray⟩ : ByteArray).size = 48 := by simp [ByteArray.size]
    omega

theorem TranscriptOutput.encoded {mem : Arm64.Memory} {work : Address} {args : Inputs}
    (done : TranscriptOutput mem work args) : EncodedByteList mem work args.sha := by
  have payload : ByteSpan mem (work + 24#64) (transcript args.commitments args.entries) := by
    unfold transcript
    apply folded_bytes encodeEntry 2112 encodeEntry_size
    · apply folded_bytes (α := Bytes48) (fun row => ⟨row.toArray⟩) 48 (fun row => by simp [ByteArray.size])
      · exact done.header
      · intro i
        have prior : i.val < args.commitments.size := by simpa using i.isLt
        have here := done.commitments ⟨i.val, prior⟩
        simp only [header_size, BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl,
          ← BitVec.ofNat_add]
        have address : 24 + (48 + 48 * i.val) = 72 + 48 * i.val := by omega
        rw [address]
        exact here
    · intro i
      have prior : i.val < args.entries.size := by simpa using i.isLt
      have here := done.entries ⟨i.val, prior⟩
      simp only [commitments_width, header_size, Array.length_toList, BitVec.add_assoc,
        ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
      have address : 24 + (48 + 48 * args.commitments.size + 2112 * i.val) =
          72 + 48 * args.commitments.size + 2112 * i.val := by omega
      rw [address]
      exact here
  refine ⟨done.size, done.offset, ?_, ?_⟩
  · change _ = BitVec.ofNat 64 (message args.commitments args.entries).bytes.size
    rw [message_size]
    exact done.count
  · intro i
    have read := payload i
    simpa only [BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl,
      ← BitVec.ofNat_add, Inputs.sha, message] using read

end Crypto.Kzg.CellChallenge
