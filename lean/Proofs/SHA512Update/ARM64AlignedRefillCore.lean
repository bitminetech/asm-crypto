import Proofs.SHA512Update.ARM64RefillOutput

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (hashAddress inputHash)
open Crypto.SHA512Blocks.ARM64 (returned CompressionResult argumentBlocks snapshot snapshot_data addresses)
open Crypto.Reference.SHA512Update (pending chain ethLibChain seeded_chain_agrees seeded_chain_from_segments
  segmentBytes refillSize refillBlockCount updateByteList)
open Crypto.Reference.SHA512Blocks (readBlocks compressBlocks)
open Crypto.SHA512Blocks.ARM64.Caller (fullEntry direct_effect UpdateTailGrants updateReturned OrdinaryABI)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

abbrev refillDirectCount (entry : Arm64.State) :=
  (refillDirectGate entry (refillCount entry)).readReg64 .x21 >>> 7

abbrev refillDirectReturned (entry : Arm64.State) :=
  returned (fullEntry (refillDirectCall entry (refillCount entry))) (refillDirectCount entry).toNat

structure AlignedTailView (base : Word) (entry : Arm64.State) (message : ByteList) : Prop where
  path : LinkedPath entry (refillDirectReturned entry)
  pc : (refillDirectReturned entry).pc = base + 180#64
  live : (refillDirectReturned entry).status = .Running
  code : (program base).CodeLoaded (refillDirectReturned entry).mem
  core : CompressionResult (fullEntry (refillDirectCall entry (refillCount entry))) (refillDirectReturned entry)
    (argumentBlocks (snapshot (fullEntry (refillDirectCall entry (refillCount entry))) (refillDirectCount entry)))
  counter : (refillDirectReturned entry).mem.read64 (entry.readReg64 .x0 + 64#64) =
    oldCount entry + messageCount entry
  tail : let k := refillCount entry
    let n := message.bytes.size - k
    TailSite entry (refillDirectReturned entry) message (k + 128 * (n / 128)) (n % 128)

attribute [local irreducible] returned

set_option maxRecDepth 4096 in
theorem aligned_refill_tail_view {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (aligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 = 0#64)
    (nonempty : refillDirectCount entry ≠ 0#64) :
    AlignedTailView base entry message := by
  let k := refillCount entry
  let n := message.bytes.size - k
  let start := k + 128 * (n / 128)
  let r := n % 128
  let q := refillDirectCount entry
  let gate := refillDirectGate entry k
  let s := refillDirectCall entry k
  let c := fullEntry s
  let t := refillDirectReturned entry
  have view := aligned_refill_view caller active complete aligned
  have place := full_refill_place_from_regions caller.opening caller.descriptor caller.updateMemory caller.updateImage
    active complete
  obtain ⟨alignedStack, writable, rights⟩ := aligned_refill_direct_admission caller permissions active complete aligned
  obtain ⟨ran, runCore, tPC, live, loaded, tCtx, tSource, tLen⟩ :=
    full_refill_direct_core caller.opening caller.descriptor place aligned nonempty alignedStack writable rights
  have core : CompressionResult c t (argumentBlocks (snapshot c q)) := runCore
  have pc : s.pc = base + 156#64 := by rw [view.cursor, if_neg nonempty]
  have into := direct_effect s pc alignedStack writable
  have ⟨savedAfterRefill, countAfterRefill⟩ := full_refill_saved_count caller active complete
  have saved (i : Fin 12) :
      s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) = entry.readReg64 (savedRegister i.val) := by
    rw [view.site.stack, view.memory]
    exact savedAfterRefill i
  have savedAfterCore := direct_saves caller pc alignedStack writable view.site.stack view.site.context saved core
  have countAfterCore : t.mem.read64 (entry.readReg64 .x0 + 64#64) = oldCount entry + messageCount entry := by
    rw [← countAfterRefill]
    apply read64_eq_of_cells
    intro j
    let p := entry.readReg64 .x0 + 64#64 + BitVec.ofNat 64 j.val
    let slot := regionSlice (initialFrame entry) 736 8
    let frame := regionSlice (initialFrame entry) 0 640
    let hash := regionSlice (initialContext entry) 0 64
    let counter := regionSlice (initialContext entry) 64 8
    have sf : 736 + 8 ≤ (initialFrame entry).bytes := by change 744 ≤ 752; decide
    have ff : 0 + 640 ≤ (initialFrame entry).bytes := by change 640 ≤ 752; decide
    have hf : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
    have cf : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
    have inCount : counter.Contains p :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid cf) j.val j.isLt
    have inCtx := regionSlice_inside _ _ _ caller.contextValid cf p inCount
    have inFrame (h : (initialFrame entry).Contains p) : False := caller.contextFrame p ⟨inCtx, h⟩
    have slotGap : 8 ≤ (p - (s.sp + 96#64)).toNat := by
      have baseEq : s.sp + 96#64 = slot.base := by
        change _ = entry.sp - 752#64 + 736#64
        rw [view.site.stack]
        bv_omega
      rw [baseEq]
      exact caller_outside_delta slot (regionSlice_valid _ _ _ caller.frameValid sf) p
        (fun h => inFrame (regionSlice_inside _ _ _ caller.frameValid sf p h))
    have frameGap : 640 ≤ (p - (c.sp - 640#64)).toNat := by
      have baseEq : c.sp - 640#64 = frame.base := by
        change _ = entry.sp - 752#64 + 0#64
        rw [show c.sp = s.sp from into.stack, view.site.stack, BitVec.sub_sub, BitVec.add_zero]
        rfl
      rw [baseEq]
      exact caller_outside_delta frame (regionSlice_valid _ _ _ caller.frameValid ff) p
        (fun h => inFrame (regionSlice_inside _ _ _ caller.frameValid ff p h))
    have hashGap : 64 ≤ (p - hashAddress c).toNat := by
      have baseEq : hashAddress c = hash.base := by
        change hashAddress c = entry.readReg64 .x0 + 0#64
        rw [BitVec.add_zero]
        exact into.context.trans view.site.context
      rw [baseEq]
      exact caller_outside_delta hash (regionSlice_valid _ _ _ caller.contextValid hf) p
        (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64) cf p ⟨h, inCount⟩)
    have here : c.mem.cells p = s.mem.cells p := by
      rw [show c.mem = _ from into.memory]
      exact write64_cells_outside _ _ _ _ slotGap
    exact (core.outside p frameGap hashGap).trans
      (here.trans (congrArg (fun (m : Arm64.Memory) => m.cells p) view.memory))
  have effect := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at gate 28#64
  have ctx : t.readReg64 .x19 = entry.readReg64 .x0 := tCtx.trans (effect.context.symm.trans view.site.context)
  have gateSrc : gate.readReg64 .x20 = entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + k) :=
    effect.source.symm.trans view.site.data
  have gateLen : (gate.readReg64 .x21).toNat = n :=
    (congrArg BitVec.toNat (show s.readReg64 .x21 = gate.readReg64 .x21 from effect.length)).symm.trans view.remaining
  have shift : q <<< 7 = BitVec.ofNat 64 (128 * (n / 128)) := by
    apply BitVec.eq_of_toNat_eq
    have bound := (gate.readReg64 .x21).isLt
    rw [gateLen] at bound
    change (gate.readReg64 .x21 >>> 7 <<< 7).toNat = _
    rw [shifted_blocks, gateLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have src : t.readReg64 .x20 = entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + start) := by
    rw [tSource, gateSrc]
    change entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + k) + (q <<< 7) = _
    rw [shift, BitVec.add_assoc, ← BitVec.ofNat_add]
    change _ = entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + (k + 128 * (n / 128)))
    rw [Nat.add_assoc]
  have rest : t.readReg64 .x21 &&& 127#64 = BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq
    have bound : r < 2^64 := by dsimp [r]; omega
    rw [tLen, BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, gateLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have stack : t.sp = entry.sp - 112#64 := core.stack.trans (into.stack.trans view.site.stack)
  have site : TailSite entry t message start r :=
    ⟨stack, ctx, src, by have := (refill_geometry caller complete).2.2; dsimp [start, n, r]; omega,
      by dsimp [r]; omega, rest, fun i => by rw [stack]; exact savedAfterCore i⟩
  exact ⟨ran, tPC, live, loaded, core, countAfterCore, site⟩

theorem reference_refill_counts {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent) (active : fill entry ≠ 0#64)
    (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat) :
    let input := readInput entry.mem (entry.readReg64 .x0)
    refillSize input message.bytes.data = refillCount entry ∧ refillBlockCount input message.bytes.data = 1 := by
  let input := readInput entry.mem (entry.readReg64 .x0)
  have liveLength : input.tail.toArray.size = (fill entry).toNat := by
    rw [Vector.size_toArray, input_count, fill_size]
  have live : input.tail.toArray.size ≠ 0 := fun h => active (BitVec.eq_of_toNat_eq (liveLength.symm.trans h))
  have sized : refillSize input message.bytes.data = refillCount entry := by
    unfold refillSize refillCount
    rw [if_neg live, liveLength, caller.payload_count, Nat.min_comm]
    rfl
  exact ⟨sized, if_pos ⟨live, sized.symm ▸ (refill_geometry caller complete).1⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem aligned_refill_core_reference {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (aligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 = 0#64)
    (nonempty : refillDirectCount entry ≠ 0#64) :
    let ctx := entry.readReg64 .x0
    (readInput (refillDirectReturned entry).mem ctx).chain =
      chain (readInput entry.mem ctx) message.bytes.data := by
  let k := refillCount entry
  let s := refillDirectCall entry k
  let c := fullEntry s
  let q := refillDirectCount entry
  let t := refillDirectReturned entry
  let ctx := entry.readReg64 .x0
  let initial := readInput entry.mem ctx
  have view := aligned_refill_view caller active complete aligned
  have tView := aligned_refill_tail_view caller permissions active complete aligned nonempty
  have pc : s.pc = base + 156#64 := by rw [view.cursor, if_neg nonempty]
  obtain ⟨stackAligned, writable, _⟩ := aligned_refill_direct_admission caller permissions active complete aligned
  have call := direct_effect s pc stackAligned writable
  have core : CompressionResult c t (argumentBlocks (snapshot c q)) := tView.core
  have ctxEq : hashAddress c = ctx := call.context.trans view.site.context
  let slot := regionSlice (initialFrame entry) 736 8
  have sf : 736 + 8 ≤ (initialFrame entry).bytes := by change 744 ≤ 752; decide
  have slotBase : s.sp + 96#64 = slot.base := by
    change _ = entry.sp - 752#64 + 736#64
    rw [view.site.stack]
    bv_omega
  have keep (p : Word) (outside : ¬ (initialFrame entry).Contains p) : c.mem.cells p = s.mem.cells p := by
    have gap := caller_outside_delta slot (regionSlice_valid _ _ _ caller.frameValid sf) p
      (fun h => outside (regionSlice_inside _ _ _ caller.frameValid sf p h))
    rw [← slotBase] at gap
    rw [show c.mem = _ from call.memory]
    exact write64_cells_outside _ _ _ _ gap
  have seed : inputHash c = (readInput s.mem ctx).chain := by
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let word : Fin 8 := ⟨i, hi⟩
    change (inputHash c).words.get word = (readInput s.mem ctx).chain.words.get word
    have read : (inputHash c).words.get word = c.mem.read64 (hashAddress c + BitVec.ofNat 64 (8 * word.val)) := by
      clear_value word
      fin_cases word <;> rfl
    rw [read, ctxEq, read_chain_word]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    let off := 8 * word.val + j.val
    let p := ctx + BitVec.ofNat 64 off
    have within : (initialContext entry).Contains p :=
      caller_region_contains_offset _ caller.contextValid off
        (by change off < 200; dsimp [off]; have := word.isLt; have := j.isLt; omega)
    exact keep p (fun h => caller.contextFrame p ⟨within, h⟩)
  have seedExact : inputHash c = compressBlocks initial.chain (readBlocks (pending initial message.bytes.data) 1) := by
    rw [seed, show s.mem = _ from view.memory,
      (full_refill_reference caller.opening caller.descriptor caller.updateMemory caller.updateImage active complete).2,
      caller.payload_matches]
  have qNat : q.toNat = (message.bytes.size - k) / 128 := by
    let gate := refillDirectGate entry k
    have eqLen := (Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at gate 28#64).length
    have count := (congrArg BitVec.toNat (show s.readReg64 .x21 = gate.readReg64 .x21 from eqLen)).symm.trans view.remaining
    change (gate.readReg64 .x21 >>> 7).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, count]
  have restBytes : (snapshot c q).data = segmentBytes message.bytes.data k (128 * q.toNat) := by
    apply Vector.ext
    intro i hi
    apply UInt8.toBitVec_inj.mp
    change i < 128 * q.toNat at hi
    have fits : k + i < message.bytes.size := by
      have h := (refill_geometry caller complete).2.2
      change k ≤ message.bytes.size at h
      omega
    have src : (addresses c).data = entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + k) :=
      call.data.trans view.site.data
    have read := snapshot_data c q ⟨i, hi⟩
    change (snapshot c q).data[i].toBitVec = _ at read
    rw [read, src, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    let p := entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + (k + i))
    have pEq : p = messageStart entry + BitVec.ofNat 64 (k + i) := by
      unfold p messageStart
      rw [caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    have inPayload : (payloadRegion entry).Contains p := by
      rw [pEq]
      exact caller_region_contains_offset _ caller.updateMemory.payloadValid _
        (by change k + i < (messageCount entry).toNat; rwa [caller.payload_count])
    have span : message.offset + message.bytes.size ≤ extent := by
      have := caller.messageFits
      have := caller.layout.2.2.2
      omega
    have inDescriptor := regionSlice_inside _ _ _ caller.descriptorValid span p (caller.payload_slice ▸ inPayload)
    have away : ¬ (initialFrame entry).Contains p := fun h => caller.frameDescriptor p ⟨h, inDescriptor⟩
    obtain ⟨_, reach⟩ := view.path
    have kept := reach.frame_outside_exclusive permissions p (fun h =>
      h.elim (fun hit => caller.contextDescriptor p ⟨hit, inDescriptor⟩) away)
    change c.mem.read8 p = _
    rw [read8_of_cell _ ((keep p away).trans kept)]
    have byte := caller.encoded.bytes ⟨k + i, fits⟩
    change entry.mem.read8 p = message.bytes[k + i]!.toBitVec at byte
    rw [byte]
    change _ = ((segmentBytes message.bytes.data k (128 * q.toNat))[i]).toBitVec
    simp only [segmentBytes, Vector.getElem_ofFn]
    rw [getElem!_pos message.bytes _ fits, getElem!_pos message.bytes.data _ fits]
    rfl
  have blocks : argumentBlocks (snapshot c q) =
      readBlocks (segmentBytes message.bytes.data k (128 * ((message.bytes.size - k) / 128))).toArray
        ((message.bytes.size - k) / 128) := by
    change readBlocks ((snapshot c q).data.toArray) q.toNat = _
    rw [restBytes]
    exact congrArg (fun n => readBlocks (segmentBytes message.bytes.data k (128 * n)).toArray n) qNat
  have segment := seeded_chain_from_segments initial message.bytes.data
  have ⟨size, first⟩ := reference_refill_counts caller active complete
  rw [seeded_chain_agrees, first, size] at segment
  change (readInput t.mem ctx).chain = chain initial message.bytes.data
  rw [segment]
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro i hi
  let word : Fin 8 := ⟨i, hi⟩
  change (readInput t.mem ctx).chain.words.get word = _
  rw [read_chain_word, ← ctxEq, core.hash, seedExact, blocks]
  rfl

set_option maxRecDepth 4096 in
theorem CallerMemory.aligned_refill_direct_update {base : Word} {entry : Arm64.State} {message : ByteList}
    {extent : Nat} (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (aligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 = 0#64)
    (nonempty : refillDirectCount entry ≠ 0#64)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + message.bytes.size < 2^64) :
    let ctx := entry.readReg64 .x0
    let input := readInput entry.mem ctx
    let r := (message.bytes.size - refillCount entry) % 128
    let out := updateReturned (refillDirectReturned entry) r
    LinkedPath entry out ∧ OrdinaryABI entry out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base entry extent).exclusive p → out.mem.cells p = entry.mem.cells p) := by
  let k := refillCount entry
  let n := message.bytes.size - k
  let r := n % 128
  let start := k + 128 * (n / 128)
  let t := refillDirectReturned entry
  let out := updateReturned t r
  have view := aligned_refill_tail_view caller permissions active complete aligned nonempty
  obtain ⟨events, replay⟩ := view.path
  have grants := tail_admission caller replay view.tail
  have exit := tail_returns grants view.pc view.code view.live caller.live
  have copy : ResidualCopy entry t out message start r := by
    refine ⟨⟨events, replay⟩, ?_, ?_⟩
    · intro i
      have h := exit.bytes i
      rw [view.tail.context, view.tail.source] at h
      rw [h, messageStart, caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
        ← BitVec.ofNat_add, Nat.add_assoc]
    · intro p gap
      exact exit.outside p (by rwa [view.tail.context])
  obtain ⟨state, hashed⟩ := full_refill_output caller permissions complete fit
    (aligned_refill_core_reference caller permissions active complete aligned nonempty) view.counter copy
  obtain ⟨tailEvents, tailReplay⟩ := exit.path
  have whole := replay.append tailReplay
  exact ⟨⟨events ++ tailEvents, whole⟩, exit.abi, state, hashed,
    fun p h => whole.frame_outside_exclusive permissions p h⟩

end Crypto.SHA512Update.ARM64
