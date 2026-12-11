import Proofs.SHA512Update.ARM64FreshTail
import Proofs.SHA512Update.ARM64RefillReference

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Update (segmentBytes readBlocks_segmentBytes pending chain count tail
  updateByteList ethLibChain seeded_chain_agrees pending_remainder)
open Crypto.Reference.SHA512Blocks (readBlocks compressBlocks)
open Crypto.SHA512Blocks.ARM64 (returned snapshot snapshot_data argumentBlocks addresses)
open Crypto.SHA512Blocks.ARM64.Caller (fullEntry direct_effect updateReturned OrdinaryABI)
open Crypto.ChaCha20 (readBytes)
open Crypto.SHA512Block.ARM64 (inputHash hashAddress)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

attribute [local irreducible] returned

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem fresh_direct_reference {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (empty : fill entry = 0#64) (nonempty : messageCount entry >>> 7 ≠ 0#64) :
    let c := fullEntry (tailOnly entry)
    let q := messageCount entry >>> 7
    let out := returned c q.toNat
    let ctx := entry.readReg64 .x0
    LinkedPath entry out ∧ (readInput out.mem ctx).chain =
      compressBlocks (readInput entry.mem ctx).chain (readBlocks message.bytes.data (message.bytes.size / 128)) := by
  let s := tailOnly entry
  let c := fullEntry s
  let q := messageCount entry >>> 7
  let out := returned c q.toNat
  let ctx := entry.readReg64 .x0
  obtain ⟨aligned, writable, rights⟩ := fresh_direct_admission caller permissions empty
  obtain ⟨ran, _, ctxEq, source, _, core, _, _, _, _, _⟩ :=
    no_buffer_direct caller.opening caller.descriptor empty nonempty aligned writable rights
  have front := described_replays caller.opening caller.descriptor
  have pc : (described entry).pc = base + 148#64 := by rw [front.cursor, if_pos empty]
  obtain ⟨⟨_, step⟩, gate, callPC⟩ := routeBlocks pc front.live front.text
  rw [front.remaining, if_neg nonempty] at callPC
  have before := direct_effect s callPC aligned writable
  have stack : s.sp = entry.sp - 112#64 := gate.stack.trans front.stack
  have hashBase : hashAddress c = ctx := ctxEq
  let slot := regionSlice (initialFrame entry) 736 8
  have fits : 736 + 8 ≤ (initialFrame entry).bytes := by change 744 ≤ 752; decide
  have slotBase : s.sp + 96#64 = slot.base := by
    change _ = entry.sp - 752#64 + 736#64
    rw [stack]
    bv_omega
  have originalSeed : inputHash c = (readInput entry.mem ctx).chain := by
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let word : Fin 8 := ⟨i, hi⟩
    change (inputHash c).words.get word = (readInput entry.mem ctx).chain.words.get word
    have read : (inputHash c).words.get word = c.mem.read64 (hashAddress c + BitVec.ofNat 64 (8 * word.val)) := by
      clear_value word
      fin_cases word <;> rfl
    rw [read, hashBase, read_chain_word]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let off := 8 * word.val + j.val
    let p := ctx + BitVec.ofNat 64 off
    have below : off < 64 := by have := word.isLt; have := j.isLt; omega
    have inHash : (initialContext entry).Contains p :=
      caller_region_contains_offset _ caller.contextValid off (by change off < 200; omega)
    have apart : ¬ slot.Contains p := fun h =>
      caller.contextFrame p ⟨inHash, regionSlice_inside _ _ _ caller.frameValid fits p h⟩
    have delta : 8 ≤ (p - (s.sp + 96#64)).toNat := by
      rw [slotBase]
      exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.frameValid fits) p apart
    have separate : 8 ≤ (p - (ctx + 64#64)).toNat := by
      let hash := regionSlice (initialContext entry) 0 64
      let count := regionSlice (initialContext entry) 64 8
      have hashFits : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
      have countFits : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
      have contained : hash.Contains p := by
        have h := caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid hashFits) off below
        change hash.Contains (hash.base + BitVec.ofNat 64 off) at h
        rw [show hash.base = ctx from BitVec.add_zero _] at h
        exact h
      exact caller_outside_delta count (regionSlice_valid _ _ _ caller.contextValid countFits) p
        (fun seen => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64)
          countFits p ⟨contained, seen⟩)
    change c.mem.cells p = entry.mem.cells p
    rw [show c.mem = _ from before.memory]
    exact (write64_cells_outside _ _ _ _ delta).trans ((congrArg (fun m => m.cells p) gate.memory).trans
      (described_cells caller.opening p
        (fun inSave => caller.opening.separateContext p ⟨inHash, inSave⟩) separate))
  have blocksCount : q.toNat = message.bytes.size / 128 := by
    change (messageCount entry >>> 7).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, caller.payload_count]
  have inputBytes : (snapshot c q).data = segmentBytes message.bytes.data 0 (128 * q.toNat) := by
    apply Vector.ext
    intro i hi
    apply UInt8.toBitVec_inj.mp
    change i < 128 * q.toNat at hi
    let j : Fin (128 * q.toNat) := ⟨i, hi⟩
    have total : 128 * q.toNat ≤ message.bytes.size := by rw [blocksCount]; omega
    have within : i < message.bytes.size := by omega
    have read := snapshot_data c q j
    change (snapshot c q).data[i].toBitVec = _ at read
    have src : (addresses c).data = messageStart entry := source
    rw [src] at read
    rw [read]
    have point : (payloadRegion entry).Contains (messageStart entry + BitVec.ofNat 64 i) :=
      caller_region_contains_offset _ caller.updateMemory.payloadValid i (by change i < (messageCount entry).toNat; rwa [caller.payload_count])
    have away := original_payload_outside caller.opening caller.updateMemory
      (⟨i, by rw [caller.payload_count]; exact within⟩ : Fin (messageCount entry).toNat)
    have descriptorSpan : message.offset + message.bytes.size ≤ extent := by
      have := caller.messageFits
      have := caller.layout.2.2.2
      omega
    have inDescriptor : (descriptorRegion entry extent).Contains (messageStart entry + BitVec.ofNat 64 i) :=
      regionSlice_inside _ _ _ caller.descriptorValid descriptorSpan _ (caller.payload_slice ▸ point)
    have offSlot := caller_outside_delta slot (regionSlice_valid _ _ _ caller.frameValid fits)
      (messageStart entry + BitVec.ofNat 64 i) (fun h =>
        caller.frameDescriptor _ ⟨regionSlice_inside _ _ _ caller.frameValid fits _ h, inDescriptor⟩)
    have mem : c.mem.cells (messageStart entry + BitVec.ofNat 64 i) =
        entry.mem.cells (messageStart entry + BitVec.ofNat 64 i) := by
      rw [show c.mem = _ from before.memory]
      exact (write64_cells_outside _ _ _ _ (by rw [slotBase]; exact offSlot)).trans
        ((congrArg (fun (m : Arm64.Memory) => m.cells (messageStart entry + BitVec.ofNat 64 i)) gate.memory).trans
          (described_cells caller.opening _ away.1 away.2))
    rw [read8_of_cell _ mem]
    rw [messageStart, caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    have readPayload := caller.encoded.bytes ⟨i, within⟩
    change _ = message.bytes[i]!.toBitVec at readPayload
    rw [readPayload]
    change _ = ((segmentBytes message.bytes.data 0 (128 * q.toNat))[i]).toBitVec
    simp only [segmentBytes, Vector.getElem_ofFn, Nat.zero_add]
    rw [getElem!_pos message.bytes i within, getElem!_pos message.bytes.data i within]
    rfl
  have blocks : argumentBlocks (snapshot c q) = readBlocks message.bytes.data (message.bytes.size / 128) := by
    change readBlocks ((snapshot c q).data.toArray) q.toNat = _
    rw [inputBytes]
    calc
      _ = readBlocks message.bytes.data q.toNat := by
        simpa only [Nat.zero_add, readBlocks] using readBlocks_segmentBytes message.bytes.data 0 q.toNat
      _ = _ := congrArg _ blocksCount
  refine ⟨ran, ?_⟩
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro i hi
  let word : Fin 8 := ⟨i, hi⟩
  change (readInput out.mem ctx).chain.words.get word = _
  rw [read_chain_word, ← hashBase, core.hash, originalSeed, blocks]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem CallerMemory.fresh_update {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (empty : fill entry = 0#64) (nonempty : messageCount entry >>> 7 ≠ 0#64)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + message.bytes.size < 2^64) :
    let ctx := entry.readReg64 .x0
    let input := readInput entry.mem ctx
    let c := fullEntry (tailOnly entry)
    let q := messageCount entry >>> 7
    let t := returned c q.toNat
    let out := updateReturned t (message.bytes.size % 128)
    LinkedPath entry out ∧ OrdinaryABI entry out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base entry extent).exclusive p → out.mem.cells p = entry.mem.cells p) := by
  let s := tailOnly entry
  let c := fullEntry s
  let q := messageCount entry >>> 7
  let t := returned c q.toNat
  let n := message.bytes.size % 128
  let out := updateReturned t n
  let ctx := entry.readReg64 .x0
  let input := readInput entry.mem ctx
  let start := 128 * (message.bytes.size / 128)
  obtain ⟨aligned, writable, rights⟩ := fresh_direct_admission caller permissions empty
  have grants := fresh_tail_admission caller permissions empty nonempty
  obtain ⟨path, abi, core, copied, outside⟩ :=
    no_buffer_direct_returns caller.opening caller.descriptor empty nonempty aligned writable rights grants
  obtain ⟨⟨_, ranToCore⟩, digest⟩ := fresh_direct_reference caller permissions empty nonempty
  have front := described_replays caller.opening caller.descriptor
  have pc : (described entry).pc = base + 148#64 := by rw [front.cursor, if_pos empty]
  obtain ⟨_, gate, callPC⟩ := routeBlocks pc front.live front.text
  rw [front.remaining, if_neg nonempty] at callPC
  have call := direct_effect s callPC aligned writable
  have sStack : s.sp = entry.sp - 112#64 := gate.stack.trans front.stack
  have frameBase : c.sp - 640#64 = (initialFrame entry).base := by
    change _ = entry.sp - 752#64
    rw [show c.sp = s.sp from call.stack, sStack, BitVec.sub_sub]
    rfl
  have ctxBase : hashAddress c = ctx := call.context.trans (gate.context.trans front.context)
  let slot := regionSlice (initialFrame entry) 736 8
  have slotFits : 736 + 8 ≤ (initialFrame entry).bytes := by change 744 ≤ 752; decide
  have slotBase : s.sp + 96#64 = slot.base := by
    change _ = entry.sp - 752#64 + 736#64
    rw [sStack]
    bv_omega
  have countObserved : (readInput out.mem ctx).count = count input message.bytes.data := by
    change out.mem.read64 (ctx + 64#64) = count input message.bytes.data
    have original : (described entry).mem.read64 (ctx + 64#64) = count input message.bytes.data := by
      rw [front.total, count, input_count]
      congr 1
      exact (BitVec.ofNat_toNat 64 (messageCount entry)).symm.trans
        (congrArg (BitVec.ofNat 64) caller.payload_count)
    rw [← original]
    apply read64_eq_of_cells
    intro i
    let off := 64 + i.val
    let p := ctx + 64#64 + BitVec.ofNat 64 i.val
    let hash := regionSlice (initialContext entry) 0 64
    let countField := regionSlice (initialContext entry) 64 8
    let tailField := regionSlice (initialContext entry) 72 n
    let frame := regionSlice (initialFrame entry) 0 640
    have cf : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
    have tf : 72 + n ≤ (initialContext entry).bytes := by change 72 + n ≤ 200; dsimp [n]; omega
    have hf : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
    have ff : 0 + 640 ≤ (initialFrame entry).bytes := by change 640 ≤ 752; decide
    have inCount : countField.Contains p :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid cf) i.val i.isLt
    have inCtx := regionSlice_inside _ _ _ caller.contextValid cf p inCount
    have noFrame : ¬ (initialFrame entry).Contains p := fun h => caller.contextFrame p ⟨inCtx, h⟩
    have tailGap : n ≤ (p - (ctx + 72#64)).toNat :=
      caller_outside_delta tailField (regionSlice_valid _ _ _ caller.contextValid tf) p
        (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 64 + 8 ≤ 72) tf p ⟨inCount, h⟩)
    have hashGap : 64 ≤ (p - hashAddress c).toNat := by
      rw [ctxBase, ← show hash.base = ctx from BitVec.add_zero _]
      exact caller_outside_delta hash (regionSlice_valid _ _ _ caller.contextValid hf) p
        (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64) cf p ⟨h, inCount⟩)
    have frameGap : 640 ≤ (p - (c.sp - 640#64)).toNat := by
      rw [frameBase, ← show frame.base = (initialFrame entry).base from BitVec.add_zero _]
      exact caller_outside_delta frame (regionSlice_valid _ _ _ caller.frameValid ff) p
        (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid ff p h))
    have slotGap : 8 ≤ (p - (s.sp + 96#64)).toNat := by
      rw [slotBase]
      exact caller_outside_delta slot (regionSlice_valid _ _ _ caller.frameValid slotFits) p
        (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid slotFits p h))
    have beforeCount : c.mem.cells p = (described entry).mem.cells p := by
      rw [show c.mem = _ from call.memory]
      exact (write64_cells_outside _ _ _ _ slotGap).trans ((congrArg (fun m => m.cells p) gate.memory))
    exact (outside p tailGap).trans ((core.outside p frameGap hashGap).trans beforeCount)
  have pendingMessage : pending input message.bytes.data = message.bytes.data := by
    have z : input.count.toNat % 128 = 0 := by
      have h := congrArg BitVec.toNat empty
      rw [fill_size] at h
      exact h
    have nil : input.tail.toArray = #[] := by
      apply Array.eq_empty_iff_size_eq_zero.mpr
      rwa [Vector.size_toArray]
    simp only [pending, nil, Array.empty_append]
  have hashes : (readInput out.mem ctx).chain = chain input message.bytes.data := by
    unfold chain
    rw [pendingMessage]
    change _ = compressBlocks input.chain (readBlocks message.bytes.data (message.bytes.size / 128))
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
    let buffer := regionSlice (initialContext entry) 72 n
    have below : off < 64 := by have := word.isLt; have := j.isLt; omega
    have hf : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
    have tf : 72 + n ≤ (initialContext entry).bytes := by change 72 + n ≤ 200; dsimp [n]; omega
    have seen : hash.Contains p := by
      have h := caller_region_contains_offset hash (regionSlice_valid _ _ _ caller.contextValid hf) off below
      rw [show hash.base = ctx from BitVec.add_zero _] at h
      exact h
    exact outside p (caller_outside_delta buffer (regionSlice_valid _ _ _ caller.contextValid tf) p
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 72) tf p ⟨seen, h⟩))
  have countRemainder : (count input message.bytes.data).toNat % 128 = n := by
    have rem := pending_remainder input message.bytes.data fit
    rw [pendingMessage] at rem
    exact rem.symm
  have copiedOriginal (i : Fin n) :
      out.mem.read8 (ctx + 72#64 + BitVec.ofNat 64 i.val) = message.bytes.data[start + i.val]!.toBitVec := by
    have blocks : q <<< 7 = BitVec.ofNat 64 start := by
      have size := (messageCount entry).isLt
      rw [caller.payload_count] at size
      apply BitVec.eq_of_toNat_eq
      change (messageCount entry >>> 7 <<< 7).toNat = _
      rw [shifted_blocks, caller.payload_count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [start]; omega)]
    have within : start + i.val < message.bytes.size := by have := i.isLt; dsimp [start, n] at *; omega
    let p := messageStart entry + BitVec.ofNat 64 (start + i.val)
    have point : (payloadRegion entry).Contains p :=
      caller_region_contains_offset _ caller.updateMemory.payloadValid _
        (by change start + i.val < (messageCount entry).toNat; rwa [caller.payload_count])
    have span : message.offset + message.bytes.size ≤ extent := by
      have := caller.messageFits
      have := caller.layout.2.2.2
      omega
    have hp := regionSlice_inside _ _ _ caller.descriptorValid span p (caller.payload_slice ▸ point)
    have off : ¬ (updateScope base entry extent).exclusive p := fun h =>
      h.elim (fun hit => caller.contextDescriptor p ⟨hit, hp⟩)
        (fun hit => caller.frameDescriptor p ⟨hit, hp⟩)
    have preserved := ranToCore.frame_outside_exclusive permissions p off
    rw [copied i, show messageCount entry >>> 7 <<< 7 = BitVec.ofNat 64 start from blocks]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, read8_of_cell _ preserved]
    change entry.mem.read8 (messageStart entry + BitVec.ofNat 64 (start + i.val)) = _
    rw [messageStart, caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    have byte := caller.encoded.bytes ⟨start + i.val, within⟩
    change _ = message.bytes[start + i.val]!.toBitVec at byte
    rw [byte, getElem!_pos message.bytes _ within, getElem!_pos message.bytes.data _ within]
    rfl
  have tails : (readInput out.mem ctx).tail.toArray = (tail input message.bytes.data fit).toArray := by
    apply Array.ext
    · rw [Vector.size_toArray, Vector.size_toArray]
      rw [countObserved]
    · intro i hlo href
      have size : i < n := by rw [Vector.size_toArray, countRemainder] at href; exact href
      apply UInt8.toBitVec_inj.mp
      change ((readBytes out.mem (ctx + 72#64) ((readInput out.mem ctx).count.toNat % 128)).toArray[i]'hlo).toBitVec = _
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      rw [copiedOriginal ⟨i, size⟩]
      have index : 128 * ((pending input message.bytes.data).size / 128) + i < (pending input message.bytes.data).size := by
        rw [pendingMessage]
        change 128 * (message.bytes.size / 128) + i < message.bytes.size
        have h := size
        dsimp [n] at h
        omega
      have indexEq : 128 * ((pending input message.bytes.data).size / 128) + i = start + i := by
        rw [pendingMessage]
        rfl
      simp only [tail, Vector.toArray_ofFn, Array.getElem_ofFn]
      rw [← getElem!_pos (pending input message.bytes.data) _ index, indexEq, pendingMessage]
  obtain ⟨events, replay⟩ := path
  exact ⟨⟨events, replay⟩, abi, ⟨hashes, countObserved, tails⟩, hashes.trans (seeded_chain_agrees _ _).symm,
    fun p away => replay.frame_outside_exclusive permissions p away⟩

end Crypto.SHA512Update.ARM64
