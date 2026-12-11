import Proofs.SHA512Update.ARM64UnalignedAdmission

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Update (pending chain ethLibChain seeded_chain_agrees seeded_chain_from_segments
  segmentBytes payload_blocks_by_copy updateByteList)
open Crypto.Reference.SHA512Blocks (readBlocks compressBlocks)
open Crypto.ChaCha20 (readBytes)
open Crypto.SHA512Blocks.ARM64.Caller (updateReturned OrdinaryABI)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells savedRegister)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

abbrev slowRounds (entry : Arm64.State) (n : Nat) :=
  unalignedRounds (refillSlowStart entry (refillCount entry)) n

abbrev slowTail (entry : Arm64.State) (n : Nat) :=
  runDecoded unalignedCheck (slowRounds entry n)

structure SlowTailView (base : Word) (entry : Arm64.State) (message : ByteList) : Prop where
  reached : let n := message.bytes.size - refillCount entry
    LinkedPath entry (slowTail entry (n / 128))
  cursor : let n := message.bytes.size - refillCount entry
    (slowTail entry (n / 128)).pc = base + 180#64
  live : let n := message.bytes.size - refillCount entry
    (slowTail entry (n / 128)).status = .Running
  code : let n := message.bytes.size - refillCount entry
    (program base).CodeLoaded (slowTail entry (n / 128)).mem
  memory : let n := message.bytes.size - refillCount entry
    (slowTail entry (n / 128)).mem = (slowRounds entry (n / 128)).mem
  view : let n := message.bytes.size - refillCount entry
    UnalignedRoundsView (refillSlowStart entry (refillCount entry)) (slowRounds entry (n / 128)) (n / 128)
  count : let n := message.bytes.size - refillCount entry
    (slowTail entry (n / 128)).mem.read64 (entry.readReg64 .x0 + 64#64) = oldCount entry + messageCount entry
  tail : let k := refillCount entry
    let n := message.bytes.size - k
    TailSite entry (slowTail entry (n / 128)) message (k + 128 * (n / 128)) (n % 128)

attribute [local irreducible] Crypto.SHA512Blocks.ARM64.returned unalignedRounds

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem refill_slow_tail {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (unaligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 ≠ 0#64) :
    SlowTailView base entry message := by
  let k := refillCount entry
  let n := message.bytes.size - k
  let s := refillSlowStart entry k
  let q := n / 128
  let x := slowRounds entry q
  let t := slowTail entry q
  let ctx := entry.readReg64 .x0
  let start := k + 128 * q
  let residual := n % 128
  have site := refill_slow_site caller active complete unaligned
  have reached := site.rounds caller permissions q (by rw [site.remaining])
  have granted := site.rounds_grants caller permissions
  have payload := site.rounds_payload caller
  have eqQ : q = (s.readReg64 .x21).toNat / 128 := by rw [site.remaining]
  have result : UnalignedRoundsView s x q :=
    unaligned_rounds_effect q (fun i h => granted i (eqQ ▸ h)) (fun i h => payload i (eqQ ▸ h))
  have fit : k ≤ message.bytes.size := (refill_geometry caller complete).2.2
  have rem : (x.readReg64 .x21).toNat = residual := by
    rw [reached.remaining]
    dsimp [residual, start, n, q]
    omega
  have short : (x.readReg64 .x21).toNat < 128 := by rw [rem]; exact Nat.mod_lt _ (by decide)
  have image : (program base).CodeLoaded x.mem := by
    obtain ⟨_, replay⟩ := reached.path
    exact replay.keepsCode caller.updateCode
  obtain ⟨finish, cursor, live, text⟩ := unaligned_tail_route reached.pc reached.live image short
  have check := unalignedCheck_effect x
  have regs (reg : Arm64.Reg) : t.readReg64 reg = x.readReg64 reg := by
    unfold Arm64.State.readReg64
    rw [show t.regs = _ from check.2.2.1, show t.sp = _ from check.2.2.2.1]
  have before : s.mem = (refillAlignedState entry k).mem := (alignment_effect _).2.2.2.1
  have ⟨saved, counter⟩ := full_refill_saved_count caller active complete
  let coreFrame := regionSlice (initialFrame entry) 0 640
  let hash := regionSlice (initialContext entry) 0 64
  let buffer := regionSlice (initialContext entry) 72 128
  let save := regionSlice (initialFrame entry) 640 96
  let countField := regionSlice (initialContext entry) 64 8
  have ff : 0 + 640 ≤ (initialFrame entry).bytes := by change 640 ≤ 752; decide
  have hf : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
  have bf : 72 + 128 ≤ (initialContext entry).bytes := by change 200 ≤ 200; decide
  have sf : 640 + 96 ≤ (initialFrame entry).bytes := by change 736 ≤ 752; decide
  have cf : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
  have frameBase : s.sp - 640#64 = coreFrame.base := by
    change _ = entry.sp - 752#64 + 0#64
    rw [site.stack, BitVec.sub_sub, BitVec.add_zero]
    rfl
  have hashBase : s.readReg64 .x19 = hash.base := by
    rw [site.context]
    exact (BitVec.add_zero _).symm
  have bufBase : s.readReg64 .x19 + 72#64 = buffer.base := by rw [site.context]; rfl
  have stay (p : Word) (f : ¬ coreFrame.Contains p) (h : ¬ hash.Contains p) (b : ¬ buffer.Contains p) :
      t.mem.cells p = (refillAlignedState entry k).mem.cells p := by
    rw [show t.mem = x.mem from check.2.1, ← before]
    apply result.outside
    constructor
    · rw [frameBase]
      exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.frameValid ff) p f
    · rw [hashBase]
      exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.contextValid hf) p h
    · rw [bufBase]
      exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.contextValid bf) p b
  have stableCount : t.mem.read64 (ctx + 64#64) = oldCount entry + messageCount entry := by
    rw [← counter]
    apply read64_eq_of_cells
    intro i
    let p := ctx + 64#64 + BitVec.ofNat 64 i.val
    have seen : countField.Contains p :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid cf) i.val i.isLt
    have inCtx := regionSlice_inside _ _ _ caller.contextValid cf p seen
    change t.mem.cells p = (refillAlignedState entry k).mem.cells p
    exact stay p
      (fun h => caller.contextFrame p ⟨inCtx, regionSlice_inside _ _ _ caller.frameValid ff p h⟩)
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64) cf p ⟨h, seen⟩)
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 64 + 8 ≤ 72) bf p ⟨seen, h⟩)
  have stack : t.sp = entry.sp - 112#64 := check.2.2.2.1.trans reached.stack
  have keepRegister (i : Fin 12) :
      t.mem.read64 (t.sp + BitVec.ofNat 64 (8 * i.val)) = entry.readReg64 (savedRegister i.val) := by
    rw [stack, ← saved i]
    apply read64_eq_of_cells
    intro j
    let off := 8 * i.val + j.val
    let p := entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have ptr : p = save.base + BitVec.ofNat 64 off := by
      change _ = entry.sp - 752#64 + 640#64 + BitVec.ofNat 64 off
      have shift : entry.sp - 112#64 = entry.sp - 752#64 + 640#64 := by bv_omega
      unfold p
      rw [shift, BitVec.add_assoc, ← BitVec.ofNat_add]
    have seen : save.Contains p := by
      rw [ptr]
      exact caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.frameValid sf) _
        (by have := i.isLt; have := j.isLt; change off < 96; dsimp [off]; omega)
    have inFrame := regionSlice_inside _ _ _ caller.frameValid sf p seen
    change t.mem.cells p = (refillAlignedState entry k).mem.cells p
    exact stay p
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.frameValid (by decide : 0 + 640 ≤ 640) sf p ⟨h, seen⟩)
      (fun h => caller.contextFrame p ⟨regionSlice_inside _ _ _ caller.contextValid hf p h, inFrame⟩)
      (fun h => caller.contextFrame p ⟨regionSlice_inside _ _ _ caller.contextValid bf p h, inFrame⟩)
  have pointer : t.readReg64 .x20 = entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + start) := by
    rw [regs, reached.data, messageStart, caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  have remainder : t.readReg64 .x21 &&& 127#64 = BitVec.ofNat 64 residual := by
    have limit : residual < 2^64 := by dsimp [residual]; omega
    apply BitVec.eq_of_toNat_eq
    rw [regs, BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, rem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit, Nat.mod_eq_of_lt (by dsimp [residual]; omega : residual < 2^7)]
  have tail : TailSite entry t message start residual := ⟨stack, (regs .x19).trans reached.context, pointer,
    by dsimp [start, residual, n, q]; omega, by dsimp [residual]; omega, remainder, keepRegister⟩
  exact ⟨reached.path.trans finish, cursor, live, text, check.2.1, result, stableCount, tail⟩

theorem read_context_chain (s : Arm64.State) (ctx : Word) (same : s.readReg64 .x19 = ctx) :
    (readInput s.mem ctx).chain = contextChain s := by
  subst ctx
  apply Crypto.Reference.SHA512Digest.stateWords_injective
  apply Vector.ext
  intro i hi
  let word : Fin 8 := ⟨i, hi⟩
  change (readInput s.mem (s.readReg64 .x19)).chain.words.get word = (contextChain s).words.get word
  rw [read_chain_word]
  clear_value word
  fin_cases word <;> first | rfl | exact congrArg s.mem.read64 (BitVec.add_zero _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem refill_slow_reference {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (unaligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 ≠ 0#64) :
    let ctx := entry.readReg64 .x0
    let n := message.bytes.size - refillCount entry
    (readInput (slowTail entry (n / 128)).mem ctx).chain = chain (readInput entry.mem ctx) message.bytes.data := by
  let k := refillCount entry
  let n := message.bytes.size - k
  let q := n / 128
  let s := refillSlowStart entry k
  let x := slowRounds entry q
  let t := slowTail entry q
  let ctx := entry.readReg64 .x0
  let initial := readInput entry.mem ctx
  have site := refill_slow_site caller active complete unaligned
  have view := refill_slow_tail caller permissions active complete unaligned
  have reached := site.rounds caller permissions q (by rw [site.remaining])
  have memory : s.mem = (refillAlignedState entry k).mem := (alignment_effect _).2.2.2.1
  have seed : contextChain s = compressBlocks initial.chain (readBlocks (pending initial message.bytes.data) 1) := by
    rw [← read_context_chain s ctx site.context, memory,
      (full_refill_reference caller.opening caller.descriptor caller.updateMemory caller.updateImage active complete).2,
      caller.payload_matches]
  have original (i : Nat) (fits : k + i < message.bytes.size) :
      s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i) = message.bytes.data[k + i]!.toBitVec := by
    let p := s.readReg64 .x20 + BitVec.ofNat 64 i
    have src : p = messageStart entry + BitVec.ofNat 64 (k + i) := by
      dsimp only [p]
      rw [site.data, BitVec.add_assoc, ← BitVec.ofNat_add]
    have inPayload : (payloadRegion entry).Contains p := by
      rw [src]
      exact caller_region_contains_offset _ caller.updateMemory.payloadValid _
        (by change k + i < (messageCount entry).toNat; rwa [caller.payload_count])
    have span : message.offset + message.bytes.size ≤ extent := by
      have := caller.messageFits
      have := caller.layout.2.2.2
      omega
    have hp := regionSlice_inside _ _ _ caller.descriptorValid span p (caller.payload_slice ▸ inPayload)
    obtain ⟨_, replay⟩ := site.path
    have kept := replay.frame_outside_exclusive permissions p (fun h =>
      h.elim (fun seen => caller.contextDescriptor p ⟨seen, hp⟩)
        (fun seen => caller.frameDescriptor p ⟨seen, hp⟩))
    change s.mem.read8 p = _
    rw [read8_of_cell _ kept, src, messageStart, caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    have byte := caller.encoded.bytes ⟨k + i, fits⟩
    change _ = message.bytes[k + i]!.toBitVec at byte
    rw [byte, getElem!_pos message.bytes _ fits, getElem!_pos message.bytes.data _ fits]
    rfl
  have blocks : unalignedBlocks s q = readBlocks (segmentBytes message.bytes.data k (128 * q)).toArray q := by
    rw [← payload_blocks_by_copy]
    unfold unalignedBlocks
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    have range := List.mem_range.mp hi
    have bits : readBytes s.mem (s.readReg64 .x20 + BitVec.ofNat 64 (128 * i)) 128 =
        segmentBytes message.bytes.data (k + 128 * i) 128 := by
      apply Vector.ext
      intro j hj
      apply UInt8.toBitVec_inj.mp
      simp only [readBytes, segmentBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [original (128 * i + j) (by
        have h := (refill_geometry caller complete).2.2
        change k ≤ message.bytes.size at h
        dsimp [q, n] at range
        omega), Nat.add_assoc]
    rw [bits]
  have segment := seeded_chain_from_segments initial message.bytes.data
  obtain ⟨amount, first⟩ := reference_refill_counts caller active complete
  rw [seeded_chain_agrees, first, amount] at segment
  change (readInput t.mem ctx).chain = chain initial message.bytes.data
  rw [show t.mem = x.mem from view.memory, read_context_chain x ctx reached.context,
    view.view.chain, seed, blocks, segment]
  rfl

set_option maxRecDepth 4096 in
theorem CallerMemory.unaligned_refill_update {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (unaligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 ≠ 0#64)
    (fit : (readInput entry.mem (entry.readReg64 .x0)).count.toNat + message.bytes.size < 2^64) :
    let ctx := entry.readReg64 .x0
    let input := readInput entry.mem ctx
    let n := message.bytes.size - refillCount entry
    let out := updateReturned (slowTail entry (n / 128)) (n % 128)
    LinkedPath entry out ∧ OrdinaryABI entry out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base entry extent).exclusive p → out.mem.cells p = entry.mem.cells p) := by
  let k := refillCount entry
  let n := message.bytes.size - k
  let t := slowTail entry (n / 128)
  let out := updateReturned t (n % 128)
  let start := k + 128 * (n / 128)
  have view := refill_slow_tail caller permissions active complete unaligned
  obtain ⟨events, replay⟩ := view.reached
  have grants := tail_admission caller replay view.tail
  have exit := tail_returns grants view.cursor view.code view.live caller.live
  have copy : ResidualCopy entry t out message start (n % 128) := by
    refine ⟨⟨events, replay⟩, ?_, ?_⟩
    · intro i
      have h := exit.bytes i
      rw [view.tail.context, view.tail.source] at h
      rw [h, messageStart, caller.encoded.offset, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
        ← BitVec.ofNat_add, Nat.add_assoc]
    · intro p gap
      exact exit.outside p (by rwa [view.tail.context])
  obtain ⟨state, hash⟩ := full_refill_output caller permissions complete fit
    (refill_slow_reference caller permissions active complete unaligned) view.count copy
  obtain ⟨tailEvents, tailReplay⟩ := exit.path
  have whole := replay.append tailReplay
  exact ⟨⟨events ++ tailEvents, whole⟩, exit.abi, state, hash,
    fun p h => whole.frame_outside_exclusive permissions p h⟩

end Crypto.SHA512Update.ARM64
