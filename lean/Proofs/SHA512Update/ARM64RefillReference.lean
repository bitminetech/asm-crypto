import Proofs.SHA512Update.ARM64FullRefillAdmission
import Proofs.SHA512Update.ARM64RefillBlock
import Proofs.SHA512Update.ARM64StreamState
import Proofs.SHA512Update.PayloadBlocks
import Proofs.SHA512Blocks.MemoryEncoding

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Update (pending segmentBytes readBlocks_segmentBytes)
open Crypto.Reference.SHA512Blocks (readBlocks compressBlocks)
open Crypto.SHA512Blocks (state_read64)
open Crypto.SHA512Blocks.ARM64 (returned snapshot argumentBlocks)
open Crypto.SHA512Block.ARM64 (inputHash hashAddress)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ChaCha20 (readBytes)

theorem read_chain_word (m : Arm64.Memory) (ctx : Word) (i : Fin 8) :
    (readInput m ctx).chain.words.get i = m.read64 (ctx + BitVec.ofNat 64 (8 * i.val)) :=
  state_read64 m ctx (readBytes m ctx 64) (fun j => by
    change _ = (readBytes m ctx 64)[j.val].toBitVec
    simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]) i

attribute [local irreducible] returned

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem full_refill_reference {base : Word} {entry : Arm64.State} (opening : Opening base entry)
    (desc : DescriptorPlacement entry) (memory : UpdateMemory entry) (image : UpdateImage base entry)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat) :
    let ctx := entry.readReg64 .x0
    let input := readInput entry.mem ctx
    let n := refillCount entry
    let out := returned (BufferSite.refill.enter (refillRouted (described entry) n)) 1
    LinkedPath entry out ∧
      (readInput out.mem ctx).chain = compressBlocks input.chain (readBlocks (pending input (readPayload entry)) 1) := by
  let ctx := entry.readReg64 .x0
  let input := readInput entry.mem ctx
  let message := readPayload entry
  let s := described entry
  let n := refillCount entry
  let k := (fill entry).toNat
  let gate := refillRouted s n
  let c := BufferSite.refill.enter gate
  let out := returned c 1
  let prior := pending input message
  let copyArea := regionSlice (initialContext entry) (72 + k) n
  let countArea := regionSlice (initialContext entry) 64 8
  have place := full_refill_place_from_regions opening desc memory image active complete
  have view := refill_view s n place.copy
  have front := described_replays opening desc
  have width : input.tail.toArray.size = k := by
    rw [Vector.size_toArray]
    exact (fill_size entry).symm
  have originalSize : prior.size = k + (messageCount entry).toNat := by
    change (pending input message).size = _
    rw [pending, Array.size_append, width, payload_size]
  have kBound : k < 128 := by change (fill entry).toNat < 128; rw [fill_size]; exact Nat.mod_lt _ (by decide)
  have nBound : n ≤ 128 - k := Nat.min_le_right _ _
  have fits : 72 + k + n ≤ (initialContext entry).bytes := by change 72 + k + n ≤ 200; omega
  have countFits : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
  have countValid := regionSlice_valid _ _ _ opening.ctxValid countFits
  have count_different (off : Nat) (bound : off < 64 ∨ 72 ≤ off ∧ off < 200) :
      8 ≤ (ctx + BitVec.ofNat 64 off - (ctx + 64#64)).toNat := by
    let point := regionSlice (initialContext entry) off 1
    have available : off + 1 ≤ (initialContext entry).bytes := by change off + 1 ≤ 200; omega
    have seen : point.Contains (ctx + BitVec.ofNat 64 off) := by
      have h := caller_region_contains_offset point (regionSlice_valid _ _ _ opening.ctxValid available) 0 (by change 0 < 1; decide)
      simpa only [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] using h
    apply caller_outside_delta countArea countValid
    intro hit
    rcases bound with small | large
    · exact regionSlices_disjoint _ _ _ _ _ opening.ctxValid (by omega : off + 1 ≤ 64) countFits _
        ⟨seen, hit⟩
    · exact regionSlices_disjoint _ _ _ _ _ opening.ctxValid large.1 available _ ⟨hit, seen⟩
  have front_word (off : Nat) (bound : off < 64 ∨ 72 ≤ off ∧ off < 200) :
      s.mem.cells (ctx + BitVec.ofNat 64 off) = entry.mem.cells (ctx + BitVec.ofNat 64 off) := by
    apply described_cells opening
    · intro save
      have loc := caller_region_contains_offset (initialContext entry) opening.ctxValid off (by change off < 200; omega)
      exact opening.separateContext _ ⟨loc, save⟩
    · exact count_different off bound
  obtain ⟨_, callPC, _⟩ := full_refill_to_call place.pc place.live place.text place.copy place.complete
  have entryEffect := BufferSite.refill.enter_effect gate callPC
  have ctxEq : hashAddress c = ctx := entryEffect.context.trans (view.context.trans front.context)
  have dest : s.readReg64 .x19 + 72#64 + s.readReg64 .x22 = copyArea.base := by
    rw [front.context, front.fillCount]
    change _ = ctx + BitVec.ofNat 64 (72 + k)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 k = fill entry from BitVec.ofNat_toNat 64 _]
  have fullState : inputHash c = input.chain := by
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i h
    let word : Fin 8 := ⟨i, h⟩
    change (inputHash c).words.get word = input.chain.words.get word
    have raw : (inputHash c).words.get word = c.mem.read64 (hashAddress c + BitVec.ofNat 64 (8 * word.val)) := by
      clear_value word
      fin_cases word <;> rfl
    rw [raw, ctxEq, read_chain_word entry.mem ctx word, show c.mem = gate.mem from entryEffect.memory]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let off := 8 * word.val + j.val
    have below : off < 64 := by have := word.isLt; have := j.isLt; omega
    let p := ctx + BitVec.ofNat 64 off
    let hash := regionSlice (initialContext entry) 0 64
    have hashFits : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
    have seen : hash.Contains p := by
      have loc := caller_region_contains_offset hash (regionSlice_valid _ _ _ opening.ctxValid hashFits) off below
      have hashBase : hash.base = ctx := by
        change ctx + 0#64 = ctx
        exact BitVec.add_zero _
      rw [hashBase] at loc
      exact loc
    have away : ¬ copyArea.Contains p := fun hit =>
      regionSlices_disjoint _ _ _ _ _ opening.ctxValid (by omega : 0 + 64 ≤ 72 + k) fits p ⟨seen, hit⟩
    have delta := caller_outside_delta _ (regionSlice_valid _ _ _ opening.ctxValid fits) p away
    exact (view.outside p (by rw [dest]; exact delta)).trans (front_word off (.inl below))
  have sample : (snapshot c 1#64).data = segmentBytes prior 0 128 := by
    apply Vector.ext
    intro j hj
    apply UInt8.toBitVec_inj.mp
    let idx : Fin 128 := ⟨j, hj⟩
    change (snapshot c 1#64).data[idx.val].toBitVec = (segmentBytes prior 0 128)[idx.val].toBitVec
    have captured := refill_snapshot_bytes place (show (s.readReg64 .x22).toNat < 128 by rw [front.fillCount]; exact kBound) idx
    rw [front.fillCount, front.context, front.source] at captured
    have less : j < 128 := hj
    have enough : 128 ≤ k + (messageCount entry).toNat := complete
    have bound : j < prior.size := by rw [originalSize]; omega
    have readSegment : (segmentBytes prior 0 128)[idx.val] = prior[j]'bound := by
      simp only [segmentBytes, Vector.getElem_ofFn, Nat.zero_add]
      exact getElem!_pos _ _ _
    calc
      _ = (if j < k then s.mem.read8 (ctx + 72#64 + BitVec.ofNat 64 j)
        else s.mem.read8 (messageStart entry + BitVec.ofNat 64 (j - k))) := captured
      _ = (prior[j]'bound).toBitVec := ?_
      _ = _ := (congrArg UInt8.toBitVec readSegment).symm
    by_cases old : j < k
    · rw [if_pos old]
      have p : prior[j]'bound = input.tail.toArray[j]'(by rw [width]; exact old) := by
        change (pending input message)[j]'bound = _
        unfold pending
        exact Array.getElem_append_left (by rw [width]; exact old)
      rw [p]
      have prefixByte : (input.tail.toArray[j]'(by rw [width]; exact old)).toBitVec =
          entry.mem.read8 (ctx + 72#64 + BitVec.ofNat 64 j) := by
        simp only [input, readInput, readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      rw [prefixByte]
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      exact read8_of_cell _ (front_word (72 + j) (.inr ⟨by omega, by omega⟩))
    · rw [if_neg old]
      have jlt : j - k < (messageCount entry).toNat := by omega
      have p : prior[j]'bound = message[j - k]'(by rw [payload_size]; exact jlt) := by
        change (pending input message)[j]'bound = _
        unfold pending
        rw [Array.getElem_append_right (by rw [width]; omega)]
        have lhsBound : j - input.tail.toArray.size < message.size := by rw [width, payload_size]; exact jlt
        have rhsBound : j - k < message.size := by rw [payload_size]; exact jlt
        calc
          _ = message[j - input.tail.toArray.size]! := (getElem!_pos message (j - input.tail.toArray.size) lhsBound).symm
          _ = message[j - k]! := congrArg (fun index => message[index]!) (congrArg (j - ·) width)
          _ = _ := getElem!_pos message (j - k) rhsBound
      rw [p]
      have dataByte : (message[j - k]'(by rw [payload_size]; exact jlt)).toBitVec =
          entry.mem.read8 (messageStart entry + BitVec.ofNat 64 (j - k)) := by
        simp only [message, readPayload, readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      rw [dataByte]
      let i : Fin (messageCount entry).toNat := ⟨j - k, jlt⟩
      have source := original_payload_outside opening memory i
      exact read8_of_cell _ (described_cells opening _ source.1 source.2)
  have blocks : argumentBlocks (snapshot c 1#64) = readBlocks prior 1 := by
    change readBlocks ((snapshot c 1#64).data.toArray) 1 = _
    rw [sample]
    simpa only [Nat.zero_add, readBlocks] using readBlocks_segmentBytes prior 0 1
  obtain ⟨path, core, _, _, _⟩ := full_refill_compression place
  refine ⟨front.path.trans path, ?_⟩
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro i h
  let word : Fin 8 := ⟨i, h⟩
  change (readInput out.mem ctx).chain.words.get word =
    (compressBlocks input.chain (readBlocks prior 1)).words.get word
  rw [read_chain_word, ← ctxEq, core.hash, fullState, blocks]

end Crypto.SHA512Update.ARM64
