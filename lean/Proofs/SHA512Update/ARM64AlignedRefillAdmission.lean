import Proofs.SHA512Update.ARM64FreshTail
import Proofs.SHA512Update.ARM64FullRefillAdmission

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Blocks.ARM64.Caller (FullBorrow UpdateTailGrants)
open Crypto.SHA512Block.ARM64 (hashAddress)
open Crypto.SHA512Blocks.ARM64 (returned CompressionResult argumentBlocks snapshot)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells savedRegister)

theorem refillCount_fits (entry : Arm64.State) :
    refillCount entry ≤ (messageCount entry).toNat := Nat.min_le_left _ _

theorem aligned_word_eight (w : Word) (aligned : w &&& 7#64 = 0#64) :
    w.toNat % 8 = 0 := by
  have same := congrArg BitVec.toNat aligned
  rw [BitVec.toNat_and, show (7#64).toNat = 2^3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at same
  exact same

structure AlignedRefillView (base : Word) (entry : Arm64.State) (message : ByteList) :
    Prop where
  path : LinkedPath entry (refillDirectCall entry (refillCount entry))
  cursor : (refillDirectCall entry (refillCount entry)).pc =
    base + (if (refillDirectGate entry (refillCount entry)).readReg64 .x21 >>> 7 = 0#64 then 180#64 else 156#64)
  site : DirectSite entry (refillDirectCall entry (refillCount entry)) message (refillCount entry)
  remaining : ((refillDirectCall entry (refillCount entry)).readReg64 .x21).toNat =
    message.bytes.size - refillCount entry
  blockCount : (refillDirectCall entry (refillCount entry)).readReg64 .x2 =
    (refillDirectGate entry (refillCount entry)).readReg64 .x21 >>> 7
  memory : (refillDirectCall entry (refillCount entry)).mem =
    (refillAlignedState entry (refillCount entry)).mem

set_option maxRecDepth 4096 in
theorem aligned_refill_view {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (aligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 = 0#64) :
    AlignedRefillView base entry message := by
  let k := refillCount entry
  let out := refillAlignedState entry k
  let gate := refillDirectGate entry k
  let call := refillDirectCall entry k
  have place := full_refill_place_from_regions caller.opening caller.descriptor caller.updateMemory caller.updateImage
    active complete
  have front := described_replays caller.opening caller.descriptor
  obtain ⟨_, _, _, _, _, stack, context, source, remaining⟩ := full_refill_resume place
  obtain ⟨before, gatePC, gateLive, gateText⟩ :=
    full_refill_direct_gate caller.opening caller.descriptor place aligned
  obtain ⟨path, block, cursor⟩ := routeBlocks gatePC gateLive gateText
  have a := alignment_effect out
  have register (r : Arm64.Reg) : gate.readReg64 r = out.readReg64 r := by
    unfold Arm64.State.readReg64
    rw [show gate.regs = out.regs from a.2.1, show gate.sp = out.sp from a.2.2.1]
  have rAlign : (call.readReg64 .x20).toNat % 8 = 0 := by
    rw [block.source, register]
    exact aligned_word_eight _ aligned
  have limit : k ≤ (messageCount entry).toNat := refillCount_fits entry
  have width : k < 2^64 := lt_of_le_of_lt limit (messageCount entry).isLt
  have rem : (gate.readReg64 .x21).toNat = message.bytes.size - k := by
    rw [register, remaining, front.remaining, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
      exact limit), BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, caller.payload_count]
  have count : (call.readReg64 .x2).toNat = (message.bytes.size - k) / 128 := by
    rw [block.count, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, rem]
  have fits : k + 128 * (call.readReg64 .x2).toNat ≤ message.bytes.size := by
    rw [count]
    rw [caller.payload_count] at limit
    omega
  have src : call.readReg64 .x20 = entry.readReg64 .x1 + BitVec.ofNat 64 (message.offset + k) := by
    rw [block.source, register, source, front.source, messageStart, caller.encoded.offset,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have site : DirectSite entry call message k :=
    ⟨block.stack.trans (a.2.2.1.trans (stack.trans front.stack)),
      block.context.trans ((register _).trans (context.trans front.context)), src, rAlign, fits⟩
  exact ⟨before.trans path, cursor, site, (congrArg BitVec.toNat block.length).trans rem,
    block.count, block.memory.trans a.2.2.2.1⟩

theorem aligned_refill_direct_admission {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (permissions : ScopedPermissions (updateScope base entry extent) entry.mem)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (aligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 = 0#64) :
    let s := refillDirectCall entry (refillCount entry)
    s.spAligned = true ∧ s.mem.canWrite (s.sp + 96#64) 8 = true ∧ FullBorrow base s := by
  have view := aligned_refill_view caller active complete aligned
  obtain ⟨_, reached⟩ := view.path
  exact direct_admission caller permissions reached view.site

attribute [local irreducible] returned

set_option maxRecDepth 4096 in
theorem full_refill_saved_count {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat) :
    let r := refillAlignedState entry (refillCount entry)
    (∀ i : Fin 12, r.mem.read64 (entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
      entry.readReg64 (savedRegister i.val)) ∧
    r.mem.read64 (entry.readReg64 .x0 + 64#64) = oldCount entry + messageCount entry := by
  let n := refillCount entry
  let k := (fill entry).toNat
  let s := described entry
  let gate := refillRouted s n
  let c := BufferSite.refill.enter gate
  let r := refillAlignedState entry n
  let copyArea := regionSlice (initialContext entry) (72 + k) n
  let coreFrame := regionSlice (initialFrame entry) 0 640
  let hash := regionSlice (initialContext entry) 0 64
  let save := regionSlice (initialFrame entry) 640 96
  let counter := regionSlice (initialContext entry) 64 8
  have place := full_refill_place_from_regions caller.opening caller.descriptor caller.updateMemory caller.updateImage
    active complete
  have front := described_replays caller.opening caller.descriptor
  have view := refill_view s n place.copy
  obtain ⟨_, pc, _⟩ := full_refill_to_call place.pc place.live place.text place.copy place.complete
  have call := BufferSite.refill.enter_effect gate pc
  obtain ⟨_, core, _, _, _⟩ := full_refill_compression place
  have effect : CompressionResult c r (argumentBlocks (snapshot c 1#64)) := core
  have hashBase : hash.base = hashAddress c := by
    change entry.readReg64 .x0 + 0#64 = _
    rw [BitVec.add_zero]
    exact (call.context.trans (view.context.trans front.context)).symm
  have frameBase : coreFrame.base = c.sp - 640#64 := by
    change entry.sp - 752#64 + 0#64 = _
    rw [BitVec.add_zero, show c.sp = gate.sp from call.stack, view.stack, front.stack, BitVec.sub_sub]
    rfl
  have copyBase : copyArea.base = s.readReg64 .x19 + 72#64 + s.readReg64 .x22 := by
    rw [front.context, front.fillCount]
    change entry.readReg64 .x0 + BitVec.ofNat 64 (72 + k) = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 k = fill entry from BitVec.ofNat_toNat 64 _]
  have cf : 72 + k + n ≤ (initialContext entry).bytes := by
    change 72 + k + n ≤ 200
    have hb : k < 128 := by change (fill entry).toNat < 128; rw [fill_size]; exact Nat.mod_lt _ (by decide)
    have hn : n ≤ 128 - k := Nat.min_le_right _ _
    omega
  have ff : 0 + 640 ≤ (initialFrame entry).bytes := by change 640 ≤ 752; decide
  have hf : 0 + 64 ≤ (initialContext entry).bytes := by change 64 ≤ 200; decide
  have sf : 640 + 96 ≤ (initialFrame entry).bytes := by change 736 ≤ 752; decide
  have nf : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
  have kept (p : Word) (hFrame : ¬ coreFrame.Contains p) (hHash : ¬ hash.Contains p)
      (hCopy : ¬ copyArea.Contains p) : r.mem.cells p = s.mem.cells p := by
    have df := caller_outside_delta coreFrame (regionSlice_valid _ _ _ caller.frameValid ff) p hFrame
    have dh := caller_outside_delta hash (regionSlice_valid _ _ _ caller.contextValid hf) p hHash
    have dc := caller_outside_delta copyArea (regionSlice_valid _ _ _ caller.contextValid cf) p hCopy
    rw [frameBase] at df
    rw [hashBase] at dh
    rw [copyBase] at dc
    exact (effect.outside p df dh).trans
      ((congrArg (fun (m : Arm64.Memory) => m.cells p) call.memory).trans (view.outside p dc))
  constructor
  · intro i
    rw [← saved_words_described caller.opening i]
    apply read64_eq_of_cells
    intro j
    let off := 8 * i.val + j.val
    let p := entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have ptr : p = save.base + BitVec.ofNat 64 off := by
      change _ = entry.sp - 752#64 + 640#64 + BitVec.ofNat 64 off
      have shift : entry.sp - 112#64 = entry.sp - 752#64 + 640#64 := by bv_omega
      unfold p
      rw [shift, BitVec.add_assoc, ← BitVec.ofNat_add]
    have inSave : save.Contains p := by
      rw [ptr]
      exact caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.frameValid sf) _
        (by have := i.isLt; have := j.isLt; change off < 96; dsimp [off]; omega)
    have inFrame := regionSlice_inside _ _ _ caller.frameValid sf p inSave
    change r.mem.cells p = s.mem.cells p
    exact kept p
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.frameValid (by decide : 0 + 640 ≤ 640) sf p ⟨h, inSave⟩)
      (fun h => caller.contextFrame p ⟨regionSlice_inside _ _ _ caller.contextValid hf p h, inFrame⟩)
      (fun h => caller.contextFrame p ⟨regionSlice_inside _ _ _ caller.contextValid cf p h, inFrame⟩)
  · rw [← front.total]
    apply read64_eq_of_cells
    intro i
    let p := entry.readReg64 .x0 + 64#64 + BitVec.ofNat 64 i.val
    have inCount : counter.Contains p :=
      caller_region_contains_offset _ (regionSlice_valid _ _ _ caller.contextValid nf) i.val i.isLt
    have inCtx := regionSlice_inside _ _ _ caller.contextValid nf p inCount
    change r.mem.cells p = s.mem.cells p
    exact kept p
      (fun h => caller.contextFrame p ⟨inCtx, regionSlice_inside _ _ _ caller.frameValid ff p h⟩)
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by decide : 0 + 64 ≤ 64) nf p ⟨h, inCount⟩)
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.contextValid (by omega : 64 + 8 ≤ 72 + k) cf p ⟨inCount, h⟩)

theorem aligned_refill_short_tail_admission {base : Word} {entry : Arm64.State} {message : ByteList} {extent : Nat}
    (caller : CallerMemory base entry message extent)
    (active : fill entry ≠ 0#64) (complete : 128 ≤ (fill entry).toNat + (messageCount entry).toNat)
    (aligned : (refillAlignedState entry (refillCount entry)).readReg64 .x20 &&& 7#64 = 0#64)
    (short : (refillDirectGate entry (refillCount entry)).readReg64 .x21 >>> 7 = 0#64) :
    UpdateTailGrants entry (refillDirectCall entry (refillCount entry)) (message.bytes.size - refillCount entry) := by
  let k := refillCount entry
  let t := refillDirectCall entry k
  let n := message.bytes.size - k
  have view := aligned_refill_view caller active complete aligned
  have stored := full_refill_saved_count caller active complete
  have valid : k ≤ message.bytes.size := by have h := refillCount_fits entry; rwa [caller.payload_count] at h
  have nShort : n < 128 := by
    have sz := congrArg BitVec.toNat short
    have size : ((refillDirectGate entry k).readReg64 .x21).toNat = n := by
      have block := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (refillDirectGate entry k) 28#64
      have same : t.readReg64 .x21 = (refillDirectGate entry k).readReg64 .x21 := block.length
      rw [← same, view.remaining]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, size] at sz
    change n / 128 = 0 at sz
    omega
  have remains : t.readReg64 .x21 &&& 127#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    have bound : n < 2^64 := by omega
    rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      view.remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nShort, Nat.mod_eq_of_lt bound]
  have site : TailSite entry t message k n := ⟨view.site.stack, view.site.context, view.site.data,
    by dsimp [n]; omega, by omega, remains, fun i => by rw [view.site.stack, view.memory]; exact stored.1 i⟩
  obtain ⟨_, path⟩ := view.path
  exact tail_admission caller path site

end Crypto.SHA512Update.ARM64
