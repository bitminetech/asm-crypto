import Proofs.SHA512Blocks.ARM64FinalHandoff

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word compress seedBlock)
open Crypto.Reference.SHA512Blocks (readBlocks compressBlocks)
open Crypto.Reference.SHA512Digest (blockAt)
open Crypto.SHA512Block (paddedSeed blockFromBytes seedBlock_bytes)
open Crypto.SHA512Block.ARM64 (SeedPadPlacement finalPadLength finalPadLength_bytes
  finalPadLength_pointers hashAddress inputHash)

private theorem blockAt_zero (bytes : Vector UInt8 128) :
    blockAt bytes.toArray 0 = blockFromBytes bytes := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, blockFromBytes, Vector.getElem_ofFn, Nat.zero_add]
  congr 2
  apply List.map_congr_left
  intro j member
  have inside : 8 * i + j < 128 := by have := List.mem_range.mp member; omega
  have arrayInside : 8 * i + j < bytes.toArray.size := by simpa only [Vector.size_toArray] using inside
  exact (getElem!_pos bytes.toArray (8 * i + j) arrayInside).trans
    (getElem!_pos bytes (8 * i + j) inside).symm

theorem shortEntry_input {base : Word} (s : Arm64.State) (seed : Vector UInt8 32)
    (pad : SeedPadPlacement s)
    (pc : (finalPadLength s).pc = base + 152#64)
    (copied : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    argumentBlocks (snapshot (shortEntry (finalPadLength s)) 1#64) = [seedBlock seed] := by
  let padded := finalPadLength s
  let start := shortEntry padded
  have ready := shortEntry_effect padded pc
  have buffer : (addresses start).data = s.readReg64 .x21 :=
    ready.data.trans (finalPadLength_pointers s pad).2.2
  have content : (snapshot start 1#64).data = paddedSeed seed := by
    apply Vector.ext
    intro i hi
    apply UInt8.toBitVec_inj.mp
    exact (snapshot_data start 1#64 ⟨i, hi⟩).trans (by
      rw [ready.memory, buffer]
      exact finalPadLength_bytes s seed pad copied ⟨i, hi⟩)
  change readBlocks (snapshot start 1#64).data.toArray 1 = _
  rw [content]
  change [blockAt (paddedSeed seed).toArray 0] = _
  rw [blockAt_zero, seedBlock_bytes]

set_option maxRecDepth 8192 in
theorem shortEntry_result {base : Word} (s : Arm64.State) (seed : Vector UInt8 32)
    (pad : SeedPadPlacement s)
    (pc : (finalPadLength s).pc = base + 152#64)
    (copied : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (call : Subcall (shortEntry (finalPadLength s)) 1#64) :
    let start := shortEntry (finalPadLength s)
    let back := returned start 1
    ∀ i : Fin 8, back.mem.read64 (hashAddress start + BitVec.ofNat 64 (8 * i.val)) =
      (compress (seedBlock seed) (inputHash start)).words.get i := by
  have h := call.result.hash
  rw [shortEntry_input s seed pad pc copied] at h
  exact h

end Crypto.SHA512Blocks.ARM64.Caller
