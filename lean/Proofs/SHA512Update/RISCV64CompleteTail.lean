import Proofs.SHA512Update.RISCV64FreshShortResult
import Proofs.SHA512Update.PayloadBlocks

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.SHA512Block.RISCV64 (seedUpdateInput)
open Crypto.SHA512Blocks.RISCV64.Caller (tailEnd tailReturned)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.SHA512Update.ARM64 (readInput StateMatches read_chain_word)
open Crypto.Reference.SHA512Update (count chain tail ethLibChain updateByteList seeded_chain_agrees
  tail_from_payload payload_remainder refillBlockCount refillSize pending_remainder)
open Crypto.ChaCha20 (readBytes)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem CallerMemory.complete_tail {base s stage message extent index n}
    (c : CallerMemory base s message extent)
    (site : TailSite base s stage message index n)
    (replay : BorrowedPhase (updateScope base s extent).protected s stage)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64)
    (available : let input := readInput s.mem (s.reg 10#5)
      refillBlockCount input message.bytes.data = 1 ∨ input.tail.toArray.size = 0)
    (start : let k := refillSize (readInput s.mem (s.reg 10#5)) message.bytes.data
      k + 128 * ((message.bytes.size - k) / 128) = index)
    (size : index + n = message.bytes.size)
    (digest : (readInput stage.mem (s.reg 10#5)).chain =
      chain (readInput s.mem (s.reg 10#5)) message.bytes.data)
    (counted : stage.mem.read64 (s.reg 10#5 + 64#64) = oldCount s + messageCount s)
    (stable : ∀ p, ¬ (contextRegion s).Contains p → ¬ (stackRegion s).Contains p → stage.mem.cells p = s.mem.cells p) :
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    let out := tailReturned stage n
    BorrowedPhase (updateScope base s extent).protected s out ∧ ReturnResult s (tailEnd stage n) out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p) := by
  let ctx := s.reg 10#5
  let input := readInput s.mem ctx
  let out := tailReturned stage n
  let dst := regionSlice (contextRegion s) 72 n
  obtain ⟨_, path⟩ := replay
  have access := c.tail_admission site path
  obtain ⟨suffix, abi, copied, framed⟩ := tail_returns (scope := updateScope base s extent) access.plan
    (by have := site.small; omega) access.length access.apart access.stack c.returnEven access.saved
  obtain ⟨_, rear⟩ := BorrowedPhase.fromPoly (suffix (c.permissions.preserved path.permissions))
  have df : 72 + n ≤ (contextRegion s).bytes := by change 72 + n ≤ 200; have := site.small; omega
  have dv := regionSlice_valid _ _ _ c.context_valid df
  have keep (p : Addr) (away : ¬ dst.Contains p) : out.mem.cells p = stage.mem.cells p := by
    apply framed p
    rw [site.context]
    exact caller_outside_delta dst dv p away
  have countMatch : (readInput out.mem ctx).count = count input message.bytes.data := by
    change out.mem.read64 (ctx + 64#64) = _
    have same : out.mem.read64 (ctx + 64#64) = stage.mem.read64 (ctx + 64#64) := by
      apply read64_eq_of_cells
      intro j
      let countField := regionSlice (contextRegion s) 64 8
      have cf : 64 + 8 ≤ (contextRegion s).bytes := by change 72 ≤ 200; decide
      have seen := caller_region_contains_offset countField (regionSlice_valid _ _ _ c.context_valid cf) j.val j.isLt
      exact keep _ (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 64 + 8 ≤ 72) df _ ⟨seen, h⟩)
    rw [same, counted]
    change oldCount s + messageCount s = oldCount s + BitVec.ofNat 64 message.bytes.size
    exact congrArg (oldCount s + ·) c.encoded.count
  have chainMatch : (readInput out.mem ctx).chain = chain input message.bytes.data := by
    rw [← digest]
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let w : Fin 8 := ⟨i, hi⟩
    change (readInput out.mem ctx).chain.words.get w = (readInput stage.mem ctx).chain.words.get w
    rw [read_chain_word, read_chain_word]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let hash := regionSlice (contextRegion s) 0 64
    have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
    have seen : hash.Contains (ctx + BitVec.ofNat 64 (8 * w.val + j.val)) := by
      have h := caller_region_contains_offset hash (regionSlice_valid _ _ _ c.context_valid hf) (8 * w.val + j.val)
        (by change 8 * w.val + j.val < 64; have := w.isLt; have := j.isLt; omega)
      rw [show hash.base = ctx from BitVec.add_zero _] at h
      exact h
    exact keep _ (fun h => regionSlices_disjoint _ _ _ _ _ c.context_valid (by decide : 0 + 64 ≤ 72) df _ ⟨seen, h⟩)
  have remRef : (count input message.bytes.data).toNat % 128 = n := by
    rw [← pending_remainder input message.bytes.data fit, payload_remainder input message.bytes.data available]
    change (message.bytes.size - refillSize input message.bytes.data) % 128 = n
    have hx : refillSize input message.bytes.data +
        128 * ((message.bytes.size - refillSize input message.bytes.data) / 128) = index := start
    omega
  have tailMatch : (readInput out.mem ctx).tail.toArray = (tail input message.bytes.data fit).toArray := by
    apply Array.ext
    · rw [Vector.size_toArray, Vector.size_toArray, countMatch]
    · intro i lhs rhs
      have idx : i < n := by rwa [Vector.size_toArray, remRef] at rhs
      have bound : index + i < message.bytes.size := by omega
      let p := s.reg 11#5 + BitVec.ofNat 64 (message.offset + (index + i))
      have atSource : (descriptorRegion s extent).Contains p := by
        apply caller_region_contains_offset _ c.descriptor_valid
        change message.offset + (index + i) < extent
        have o := c.layout.2.2.1
        have payload := c.layout.2.2.2
        have fits := c.fits
        omega
      have original := c.encoded.bytes ⟨index + i, bound⟩
      change s.mem.read8 p = message.bytes[index + i]!.toBitVec at original
      have bit := copied ⟨i, idx⟩
      rw [site.context, site.payload] at bit
      have address : s.reg 11#5 + BitVec.ofNat 64 (message.offset + index) + BitVec.ofNat 64 i = p := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      change out.mem.read8 (ctx + 72#64 + BitVec.ofNat 64 i) =
        stage.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 (message.offset + index) + BitVec.ofNat 64 i) at bit
      rw [address] at bit
      have piece := tail_from_payload input message.bytes.data fit available ⟨i, by rwa [Vector.size_toArray] at rhs⟩
      change (tail input message.bytes.data fit)[i]'(by rwa [Vector.size_toArray] at rhs) =
        message.bytes.data[refillSize input message.bytes.data +
          128 * ((message.bytes.size - refillSize input message.bytes.data) / 128) + i]! at piece
      rw [show refillSize input message.bytes.data + 128 * ((message.bytes.size - refillSize input message.bytes.data) / 128)
        = index from start] at piece
      apply UInt8.toBitVec_inj.mp
      change ((readBytes out.mem (ctx + 72#64) ((readInput out.mem ctx).count.toNat % 128)).toArray[i]'lhs).toBitVec =
        ((tail input message.bytes.data fit)[i]'(by rwa [Vector.size_toArray] at rhs)).toBitVec
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      rw [bit, read8_of_cell p (stable p (fun h => c.contextDescriptor p ⟨h, atSource⟩)
        (fun h => c.stackDescriptor p ⟨h, atSource⟩)), original, piece,
        getElem!_pos message.bytes (index + i) bound, getElem!_pos message.bytes.data (index + i) bound]
      rfl
  exact ⟨⟨_, path.append rear⟩, abi, ⟨chainMatch, countMatch, tailMatch⟩,
    chainMatch.trans (seeded_chain_agrees _ _).symm, fun p outside =>
      (keep p (fun h => outside (.inl (regionSlice_inside _ _ _ c.context_valid df p h)))).trans
        (stable p (fun h => outside (.inl h)) (fun h => outside (.inr h)))⟩

end Crypto.SHA512Update.RISCV64
