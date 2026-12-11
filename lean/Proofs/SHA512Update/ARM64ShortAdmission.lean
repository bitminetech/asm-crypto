import Proofs.SHA512Update.ARM64Tail
import Proofs.SHA512Update.ARM64BufferAdmission

namespace Crypto.SHA512Update.ARM64

open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported
  (runDecoded caller_region_contains_offset caller_outside_delta caller_region_read write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells frameMem writeWords_word)
open Crypto.SHA512OneShot.ARM64 (CopyGrants tailArguments_effect copyPrefix copyPrefix_effect)
open Crypto.SHA512Block.ARM64 (updateTailArgsCode seedCopyTest_effect)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI UpdateTailGrants updateReady updateReturned)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath subAligned)

def payloadRegion (entry : Arm64.State) : Region :=
  ⟨messageStart entry, (messageCount entry).toNat⟩

structure UpdateMemory (entry : Arm64.State) : Prop where
  payloadValid : (payloadRegion entry).Valid
  contextPayload : (initialContext entry).Disjoint (payloadRegion entry)
  savedPayload : (saveArea entry).Disjoint (payloadRegion entry)
  inputRead : ∀ p, (payloadRegion entry).Contains p → entry.mem.canRead p 1 = true
  contextWrite : ∀ p, (initialContext entry).Contains p → entry.mem.canWrite p 1 = true
  savedRead : ∀ p, (saveArea entry).Contains p → entry.mem.canRead p 1 = true

private theorem short_size (x : Word) (h : x >>> 7 = 0#64) : x.toNat < 128 := by
  have v := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at v
  change x.toNat / 128 = 0 at v
  omega

set_option maxHeartbeats 1200000 in
theorem saved_words_described {base : Word} {entry : Arm64.State} (opening : Opening base entry)
    (i : Fin 12) : (described entry).mem.read64 (entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
      entry.readReg64 (savedRegister i.val) := by
  let p := entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)
  have enter := opened_replays opening
  have view := front_effect (opened entry) enter.grants
  have same : (described entry).mem.read64 p = (opened entry).mem.read64 p := by
    apply read64_eq_of_cells
    intro j
    have inFrame : (saveArea entry).Contains (p + BitVec.ofNat 64 j.val) := by
      change (saveArea entry).Contains ((saveArea entry).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ opening.saveValid _ (by
        have := i.isLt
        have := j.isLt
        change 8 * i.val + j.val < 112
        omega)
    let count := regionSlice (initialContext entry) 64 8
    have fits : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
    have outside : ¬ count.Contains (p + BitVec.ofNat 64 j.val) := fun h =>
      opening.separateContext _ ⟨regionSlice_inside _ _ _ opening.ctxValid fits _ h, inFrame⟩
    have delta := caller_outside_delta count (regionSlice_valid _ _ _ opening.ctxValid fits) _ outside
    have effect : (described entry).mem = _ := view.memory
    rw [effect, enter.context]
    exact write64_cells_outside _ _ _ _ delta
  rw [same, opened_effect opening]
  change (frameMem entry 112#64).read64 p = _
  exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

theorem short_tail_grants {base : Word} {entry : Arm64.State} (opening : Opening base entry)
    (desc : DescriptorPlacement entry) (memory : UpdateMemory entry)
    (short : messageCount entry >>> 7 = 0#64) :
    UpdateTailGrants entry (tailOnly entry) (messageCount entry).toNat := by
  let tail := tailOnly entry
  let copy := runDecoded updateTailArgsCode tail
  let n := (messageCount entry).toNat
  let dst := regionSlice (initialContext entry) 72 n
  have nSmall : n < 128 := short_size _ short
  have dstFits : 72 + n ≤ (initialContext entry).bytes := by
    change 72 + n ≤ 200
    omega
  have dstValid := regionSlice_valid _ _ _ opening.ctxValid dstFits
  have pre := described_replays opening desc
  have gate := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (described entry) 28#64
  have args := tailArguments_effect tail
  have src : copy.readReg64 .x20 = messageStart entry := args.source.trans (gate.source.trans pre.source)
  have dest : copy.readReg64 .x11 = dst.base :=
    args.target.trans (congrArg (· + 72#64) (gate.context.trans pre.context))
  have length : tail.readReg64 .x21 = messageCount entry := gate.length.trans pre.remaining
  have cells : copy.mem = (described entry).mem := args.memory.trans gate.memory
  obtain ⟨_, observed⟩ := pre.path
  have copyGrants : CopyGrants copy n := by
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [args.count, length]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt nSmall, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (messageCount entry).isLt]
    · intro i
      rw [src, cells]
      have atInput := caller_region_contains_offset (payloadRegion entry) memory.payloadValid i.val i.isLt
      exact observed.keepsReadable _ _ (memory.inputRead _ atInput)
    · intro i
      rw [dest, cells]
      have inside := caller_region_contains_offset dst dstValid i.val i.isLt
      exact observed.keepsWritable _ _
        (memory.contextWrite _ (regionSlice_inside _ _ _ opening.ctxValid dstFits _ inside))
    · intro i
      rw [src, dest]
      have atInput := caller_region_contains_offset (payloadRegion entry) memory.payloadValid i.val i.isLt
      apply caller_outside_delta dst dstValid
      intro inside
      exact memory.contextPayload _ ⟨regionSlice_inside _ _ _ opening.ctxValid dstFits _ inside, atInput⟩
  have moving := copyPrefix_effect copy n copyGrants n (Nat.le_refl n)
  have done := seedCopyTest_effect (copyPrefix copy n)
  have aligned := subAligned entry.sp 112 (by have := opening.stackSpace; omega)
    (by decide) (beq_iff_eq.mp opening.aligned)
  refine ⟨copyGrants, aligned, done.stack.trans (moving.stack.trans (args.stack.trans (gate.stack.trans pre.stack))),
    ?_, ?_⟩
  · intro i
    have readable := caller_region_read entry.mem (saveArea entry) opening.saveValid memory.savedRead
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)
    have preserved := moving.read _ 8 (by rw [cells]; exact observed.keepsReadable _ _ readable)
    have returned : (updateReady tail n).mem = (copyPrefix copy n).mem := done.memory
    rw [returned]
    exact preserved
  · intro i
    rw [← saved_words_described opening i]
    apply read64_eq_of_cells
    intro j
    let p := entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have inFrame : (saveArea entry).Contains p := by
      change (saveArea entry).Contains ((saveArea entry).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ opening.saveValid _ (by
        have := i.isLt
        have := j.isLt
        change 8 * i.val + j.val < 112
        omega)
    have outside : ¬ dst.Contains p := fun hit =>
      opening.separateContext _ ⟨regionSlice_inside _ _ _ opening.ctxValid dstFits _ hit, inFrame⟩
    have bound : n ≤ (p - copy.readReg64 .x11).toNat := by
      rw [dest]
      exact caller_outside_delta dst dstValid p outside
    have returned : (updateReady tail n).mem = (copyPrefix copy n).mem := done.memory
    rw [returned]
    exact (moving.outside p bound).trans (congrArg (fun m : Arm64.Memory => m.cells p) cells)

theorem original_payload_outside {base : Word} {entry : Arm64.State}
    (opening : Opening base entry) (memory : UpdateMemory entry) (i : Fin (messageCount entry).toNat) :
    let p := messageStart entry + BitVec.ofNat 64 i.val
    ¬ (saveArea entry).Contains p ∧ 8 ≤ (p - (entry.readReg64 .x0 + 64#64)).toNat := by
  let p := messageStart entry + BitVec.ofNat 64 i.val
  let count := regionSlice (initialContext entry) 64 8
  have fits : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
  have input : (payloadRegion entry).Contains p :=
    caller_region_contains_offset _ memory.payloadValid i.val i.isLt
  have outside : ¬ count.Contains p := fun loc =>
    memory.contextPayload p ⟨regionSlice_inside _ _ _ opening.ctxValid fits _ loc, input⟩
  exact ⟨fun loc => memory.savedPayload p ⟨loc, input⟩,
    caller_outside_delta _ (regionSlice_valid _ _ _ opening.ctxValid fits) _ outside⟩

theorem fresh_short_from_regions {base : Word} {entry : Arm64.State}
    (opening : Opening base entry) (desc : DescriptorPlacement entry) (memory : UpdateMemory entry)
    (empty : fill entry = 0#64) (short : messageCount entry >>> 7 = 0#64)
    (fit : (oldCount entry).toNat + (messageCount entry).toNat < 2^64) :
    let n := (messageCount entry).toNat
    let out := updateReturned (tailOnly entry) n
    LinkedPath entry out ∧ OrdinaryABI entry out ∧
      (out.mem.read64 (entry.readReg64 .x0 + 64#64)).toNat = (oldCount entry).toNat + n ∧
      (∀ i : Fin n, out.mem.read8 (entry.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) =
        entry.mem.read8 (messageStart entry + BitVec.ofNat 64 i.val)) ∧
      (∀ p, ¬ (saveArea entry).Contains p →
        8 ≤ (p - (entry.readReg64 .x0 + 64#64)).toNat →
        n ≤ (p - (entry.readReg64 .x0 + 72#64)).toNat → out.mem.cells p = entry.mem.cells p) := by
  obtain ⟨path, abi, _, count, bytes, outside⟩ :=
    no_buffer_no_blocks_original opening desc empty short (short_tail_grants opening desc memory short)
      (original_payload_outside opening memory)
  refine ⟨path, abi, ?_, bytes, outside⟩
  rw [count, BitVec.toNat_add, Nat.mod_eq_of_lt fit]

end Crypto.SHA512Update.ARM64
