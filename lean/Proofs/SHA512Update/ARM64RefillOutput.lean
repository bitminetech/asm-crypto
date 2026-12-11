import Proofs.SHA512Update.ARM64AlignedRefillAdmission
import Proofs.SHA512Update.ARM64RefillReference

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Update (pending chain count tail updateByteList ethLibChain
  seeded_chain_agrees pending_remainder pending_message_byte)
open Crypto.Reference.SHA512Blocks (readBlocks compressBlocks)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI updateReturned)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

theorem refill_geometry {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat) :
    let input := readInput entry.mem (entry.readReg64 .x0)
    let k := refillCount entry
    let remaining := message.bytes.size - k
    input.tail.toArray.size + k = 128 ∧
      (pending input message.bytes.data).size = 128 + remaining ∧ k ≤ message.bytes.size := by
  let input := readInput entry.mem (entry.readReg64 .x0)
  let k := refillCount entry
  have fillLen : input.tail.toArray.size = (fill entry).toNat := by
    rw [Vector.size_toArray, input_count, fill_size]
  have small : (fill entry).toNat < 128 := by rw [fill_size]; exact Nat.mod_lt _ (by decide)
  have exactK : k = 128 - (fill entry).toNat := by
    change min (messageCount entry).toNat (128 - (fill entry).toNat) = _
    exact Nat.min_eq_right (by omega)
  have fits : k ≤ message.bytes.size := by have h := refillCount_fits entry; rwa [caller.payload_count] at h
  refine ⟨?_, ?_, fits⟩
  · change input.tail.toArray.size + k = 128
    omega
  ·
    rw [pending, Array.size_append, fillLen]
    change (fill entry).toNat + message.bytes.size = _
    omega

structure ResidualCopy (entry t out : Arm64.State) (message : ByteList) (start n : Nat) : Prop where
  sourceReplay : LinkedPath entry t
  bytes : ∀ i : Fin n,
    out.mem.read8 (entry.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) =
      t.mem.read8 (messageStart entry + BitVec.ofNat 64 (start + i.val))
  outside : ∀ p, n ≤ (p - (entry.readReg64 .x0 + 72#64)).toNat → out.mem.cells p = t.mem.cells p

theorem ResidualCopy.original_bytes {base : Word} {entry t out : Arm64.State} {message : ByteList}
    {extent start n : Nat} (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (copy : ResidualCopy entry t out message start n) (fits : start + n ≤ message.bytes.size) :
    ∀ i : Fin n, out.mem.read8 (entry.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) =
      message.bytes.data[start + i.val]!.toBitVec := by
  intro i
  let p := messageStart entry + BitVec.ofNat 64 (start + i.val)
  have lt : start + i.val < message.bytes.size := by have := i.isLt; omega
  have point : (payloadRegion entry).Contains p := caller_region_contains_offset _ caller.updateMemory.payloadValid _
    (by change start + i.val < (messageCount entry).toNat; rwa [caller.payload_count])
  have span : message.offset + message.bytes.size ≤ extent := by
    have := caller.messageFits
    have := caller.layout.2.2.2
    omega
  have hp := regionSlice_inside _ _ _ caller.descriptorValid span p (caller.payload_slice ▸ point)
  have off : ¬ (updateScope base entry extent).exclusive p := fun h =>
    h.elim (fun hit => caller.contextDescriptor p ⟨hit, hp⟩)
      (fun hit => caller.frameDescriptor p ⟨hit, hp⟩)
  obtain ⟨_, ran⟩ := copy.sourceReplay
  have kept := ran.frame_outside_exclusive permissions p off
  rw [copy.bytes i, read8_of_cell _ kept]
  change entry.mem.read8 (messageStart entry + BitVec.ofNat 64 (start + i.val)) = _
  rw [messageStart, caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  have byte := caller.encoded.bytes ⟨start + i.val, lt⟩
  change _ = message.bytes[start + i.val]!.toBitVec at byte
  rw [byte, getElem!_pos message.bytes _ lt, getElem!_pos message.bytes.data _ lt]
  rfl

set_option maxRecDepth 4096 in
theorem full_refill_output {base : Word} {entry t out : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + message.bytes.size < 2^64)
    (digest : (readInput t.mem (entry.readReg64 .x0)).chain =
      chain (readInput entry.mem (entry.readReg64 .x0)) message.bytes.data)
    (countStored : t.mem.read64 (entry.readReg64 .x0 + 64#64) = oldCount entry + messageCount entry)
    (copy : let k := refillCount entry
      let rem := message.bytes.size - k
      ResidualCopy entry t out message (k + 128 * (rem / 128)) (rem % 128)) :
    let ctx := entry.readReg64 .x0
    let input := readInput entry.mem ctx
    StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data := by
  let ctx := entry.readReg64 .x0
  let input := readInput entry.mem ctx
  let k := refillCount entry
  let rem := message.bytes.size - k
  let start := k + 128 * (rem / 128)
  let n := rem % 128
  obtain ⟨width, pendingLen, firstFits⟩ := refill_geometry caller complete
  have tailFits : 72 + n ≤ (initialContext entry).bytes := by change 72 + n ≤ 200; dsimp [n]; omega
  let buf := regionSlice (initialContext entry) 72 n
  have untouched (p : Word) (h : ¬ buf.Contains p) : out.mem.cells p = t.mem.cells p :=
    copy.outside p (caller_outside_delta buf (regionSlice_valid _ _ _ caller.contextValid tailFits) p h)
  have resultChain : (readInput out.mem ctx).chain = chain input message.bytes.data := by
    rw [← digest]
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let word : Fin 8 := ⟨i, hi⟩
    change (readInput out.mem ctx).chain.words.get word = (readInput t.mem ctx).chain.words.get word
    rw [read_chain_word, read_chain_word]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let off := 8 * word.val + j.val
    let p := ctx + BitVec.ofNat 64 off
    let hash := regionSlice (initialContext entry) 0 64
    have below : off < 64 := by have := word.isLt; have := j.isLt; omega
    have hf : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
    have seen : hash.Contains p := by
      have h := caller_region_contains_offset hash (regionSlice_valid _ _ _ caller.contextValid hf) off below
      rw [show hash.base = ctx from BitVec.add_zero _] at h
      exact h
    exact untouched p (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid
      (by decide : 0 + 64 ≤ 72) tailFits p ⟨seen, h⟩)
  have resultCount : (readInput out.mem ctx).count = count input message.bytes.data := by
    change out.mem.read64 (ctx + 64#64) = _
    have stored : t.mem.read64 (ctx + 64#64) = count input message.bytes.data := by
      rw [countStored, count, input_count]
      congr 1
      exact (BitVec.ofNat_toNat 64 (messageCount entry)).symm.trans (congrArg (BitVec.ofNat 64) caller.payload_count)
    rw [← stored]
    apply read64_eq_of_cells
    intro j
    let p := ctx + 64#64 + BitVec.ofNat 64 j.val
    let counter := regionSlice (initialContext entry) 64 8
    have cf : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
    have inCount : counter.Contains p :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid cf) j.val j.isLt
    exact untouched p (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid
      (by decide : 64 + 8 ≤ 72) tailFits p ⟨inCount, h⟩)
  have remain : (count input message.bytes.data).toNat % 128 = n := by
    rw [← pending_remainder input message.bytes.data fit, pendingLen]
    change (128 + rem) % 128 = rem % 128
    omega
  have copied := copy.original_bytes caller permissions (by change start + n ≤ _; dsimp [start, n, rem]; omega)
  have resultTail : (readInput out.mem ctx).tail.toArray = (tail input message.bytes.data fit).toArray := by
    apply Array.ext
    · rw [Vector.size_toArray, Vector.size_toArray, show (readInput out.mem ctx).count = _ from resultCount]
    · intro i hlo href
      have isTail : i < n := by rw [Vector.size_toArray, remain] at href; exact href
      apply UInt8.toBitVec_inj.mp
      change ((readBytes out.mem (ctx + 72#64) ((readInput out.mem ctx).count.toNat % 128)).toArray[i]'hlo).toBitVec = _
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      rw [copied ⟨i, isTail⟩]
      let j := 128 * ((pending input message.bytes.data).size / 128) + i
      have index : j < (pending input message.bytes.data).size := by
        dsimp only [j]
        rw [pendingLen]
        dsimp [n] at isTail
        omega
      have indexEq : j = input.tail.toArray.size + (start + i) := by
        change input.tail.toArray.size + k = 128 at width
        dsimp only [j]
        rw [pendingLen]
        dsimp [start]
        omega
      have messageFit : start + i < message.bytes.data.size := by
        change start + i < message.bytes.size
        dsimp [start, n, rem] at *
        omega
      simp only [tail, Vector.toArray_ofFn, Array.getElem_ofFn]
      rw [← getElem!_pos (pending input message.bytes.data) _ index]
      change _ = (pending input message.bytes.data)[j]!.toBitVec
      rw [indexEq, pending_message_byte _ _ _ messageFit]
  exact ⟨⟨resultChain, resultCount, resultTail⟩, resultChain.trans (seeded_chain_agrees _ _).symm⟩

set_option maxRecDepth 4096 in
theorem CallerMemory.aligned_refill_short_update {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (aligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 = 0#64)
    (short : (refillDirectGate entry (refillCount entry)).readReg64 .x21 >>> 7 = 0#64)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + message.bytes.size < 2^64) :
    let ctx := entry.readReg64 .x0
    let input := readInput entry.mem ctx
    let r := refillCount entry
    let t := refillDirectCall entry r
    let out := updateReturned t (message.bytes.size - r)
    LinkedPath entry out ∧ OrdinaryABI entry out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base entry extent).exclusive p → out.mem.cells p = entry.mem.cells p) := by
  let k := refillCount entry
  let t := refillDirectCall entry k
  let remaining := message.bytes.size - k
  let out := updateReturned t remaining
  let ctx := entry.readReg64 .x0
  let input := readInput entry.mem ctx
  have place := full_refill_place_from_regions caller.opening caller.descriptor caller.updateMemory caller.updateImage
    active complete
  have view := aligned_refill_view caller active complete aligned
  have grants := aligned_refill_short_tail_admission caller active complete aligned short
  obtain ⟨path, abi, copied, outside⟩ :=
    full_refill_short_tail_returns caller.opening caller.descriptor place aligned short grants
  have shortRem : remaining < 128 := by
    have atGate := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (refillDirectGate entry k) 28#64
    have reg : t.readReg64 .x21 = (refillDirectGate entry k).readReg64 .x21 := atGate.length
    have z := congrArg BitVec.toNat short
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← reg, view.remaining] at z
    change remaining / 128 = 0 at z
    omega
  have ⟨_, bounds, _⟩ := refill_geometry caller complete
  have firstBlock : (pending input message.bytes.data).size / 128 = 1 := by
    rw [bounds]
    change (128 + remaining) / 128 = 1
    omega
  have coreDigest := (full_refill_reference caller.opening caller.descriptor caller.updateMemory caller.updateImage
    active complete).2
  have digest : (readInput t.mem ctx).chain = chain input message.bytes.data := by
    change (readInput t.mem ctx).chain = _
    rw [show t.mem = _ from view.memory, coreDigest, caller.payload_matches, chain]
    change compressBlocks input.chain (readBlocks (pending input message.bytes.data) 1) =
      compressBlocks input.chain
        (readBlocks (pending input message.bytes.data) ((pending input message.bytes.data).size / 128))
    rw [firstBlock]
  have counter : t.mem.read64 (ctx + 64#64) = oldCount entry + messageCount entry := by
    rw [show t.mem = _ from view.memory]
    exact (full_refill_saved_count caller active complete).2
  have residual : ResidualCopy entry t out message k remaining := by
    refine ⟨view.path, ?_, ?_⟩
    · intro i
      rw [view.site.context, view.site.data] at copied
      rw [copied i, messageStart, caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    · intro p gap
      exact outside p (by rwa [view.site.context])
  have copy : ResidualCopy entry t out message (k + 128 * (remaining / 128)) (remaining % 128) := by
    simpa only [Nat.div_eq_of_lt shortRem, Nat.mod_eq_of_lt shortRem, Nat.mul_zero, Nat.add_zero] using residual
  obtain ⟨state, hashed⟩ := full_refill_output caller permissions complete fit digest counter copy
  obtain ⟨trace, replay⟩ := path
  exact ⟨⟨trace, replay⟩, abi, state, hashed, fun p h => replay.frame_outside_exclusive permissions p h⟩

end Crypto.SHA512Update.ARM64
