import Proofs.SHA512Blocks.RISCV64Subcall

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.ChaCha20 (readBytes)
open Crypto.Reference.SHA512Block (Word State compress)
open Crypto.Reference.SHA512Blocks (sha512Blocks compressBlocks readBlocks readState)
open Crypto.Reference.SHA512Digest (blockAt)
open Crypto.SHA512Block.RISCV64 (wordOffset)

private theorem blockAt_fromArray (bytes message : Array UInt8) (offset : Nat)
    (contents : ∀ j < 128, bytes[j]! = message[offset + j]!) :
    blockAt bytes 0 = blockAt message offset := by
  apply Vector.ext
  intro i within
  simp only [blockAt, Vector.getElem_ofFn, Nat.zero_add]
  congr 2
  apply List.map_congr_left
  intro j member
  have fit : 8 * i + j < 128 := by have := List.mem_range.mp member; omega
  rw [Nat.add_assoc offset]
  exact contents _ fit

private theorem blockAt_fromVector {n : Nat} (bytes : Vector UInt8 n) (size : 128 ≤ n)
    (mem : Arm64.Memory) (p : Word) (message : Array UInt8) (offset : Nat)
    (encoded : ∀ j : Fin n, mem.read8 (p + BitVec.ofNat 64 j.val) = bytes[j].toBitVec)
    (contents : ∀ j < 128, UInt8.ofBitVec (mem.read8 (p + BitVec.ofNat 64 j)) = message[offset + j]!) :
    blockAt bytes.toArray 0 = blockAt message offset := by
  apply blockAt_fromArray
  intro j bound
  have idx : j < n := bound.trans_le size
  have fit : j < bytes.toArray.size := by simpa only [Vector.size_toArray] using idx
  have byte := encoded ⟨j, idx⟩
  have same : bytes.toArray[j]'fit = bytes[j]'idx := rfl
  exact (getElem!_pos bytes.toArray j fit).trans
    (same.trans ((congrArg UInt8.ofBitVec byte).symm.trans (contents j bound)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem Subcall.singleBlock {s : CPU} (sub : Subcall s 1#64) (message : Array UInt8) (offset : Nat) (input : State)
    (contents : ∀ j < 128,
      UInt8.ofBitVec (s.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 j)) = message[offset + j]!)
    (hash : ∀ i : Fin 8, s.mem.read64 (s.reg 10#5 + wordOffset i.val) = input.words.get i)
    (i : Fin 8) :
    (returned s 1).mem.read64 (s.reg 10#5 + wordOffset i.val) = (compress (blockAt message offset) input).words.get i := by
  let args := snapshot s 1#64
  have words (j : Fin 8) : (readState args.state).words.get j = input.words.get j :=
    (state_read64 s.mem (s.reg 10#5) args.state sub.encoding.1 j).trans (hash j)
  have start : readState args.state = input := by
    apply (State.mk.injEq ..).mpr
    exact ⟨words 0, words 1, words 2, words 3, words 4, words 5, words 6, words 7⟩
  have blocks : readBlocks args.data.toArray (1#64).toNat = [blockAt message offset] := by
    change [blockAt args.data.toArray 0] = _
    have same := blockAt_fromVector args.data (by change 128 ≤ 128 * (1#64).toNat; decide) s.mem (s.reg 11#5) message offset sub.encoding.2.1 contents
    exact congrArg (fun block => [block]) same
  have ref := (sub.reference i).2
  have output : (sha512Blocks (readState args.state) args.data.toArray (1#64).toNat).2 =
      compress (blockAt message offset) input := by
    simp only [sha512Blocks, start, blocks, compressBlocks, List.foldl_cons, List.foldl_nil]
  have count : (1#64).toNat = 1 := rfl
  exact (congrArg (fun n : Nat => (returned s n).mem.read64 (s.reg 10#5 + wordOffset i.val)) count).symm.trans
    (ref.trans (congrArg (fun state => state.words.get i) output))

end Crypto.SHA512Blocks.RISCV64
