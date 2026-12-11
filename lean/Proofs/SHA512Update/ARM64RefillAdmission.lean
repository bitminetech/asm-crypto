import Proofs.SHA512Update.ARM64ShortAdmission
import Proofs.SHA512Update.ARM64RefillView

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.SHA512OneShot.ARM64 (CopyGrants copyPrefix copyPrefix_effect)
open Crypto.SHA512Block.ARM64 (seedCopyTest_effect)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath subAligned)

def refillCount (s : Arm64.State) : Nat :=
  min (messageCount s).toNat (128 - (fill s).toNat)

theorem fill_size (s : Arm64.State) : (fill s).toNat = (oldCount s).toNat % 128 := by
  rw [fill, BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem refill_count_word {base : Word} {entry : Arm64.State} (opening : Opening base entry)
    (desc : DescriptorPlacement entry) :
    copyAmount (described entry) = BitVec.ofNat 64 (refillCount entry) := by
  have front := described_replays opening desc
  have fillBound : (fill entry).toNat < 128 := by
    rw [fill_size]
    exact Nat.mod_lt _ (by decide)
  have space : (128#64 - fill entry).toNat = 128 - (fill entry).toNat :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact Nat.le_of_lt fillBound)
  have fits : refillCount entry < 2^64 := (Nat.min_le_left _ _).trans_lt (messageCount entry).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold copyAmount refillCount
  rw [front.remaining, front.fillCount]
  dsimp only
  rw [space]
  split
  next small => exact (Nat.min_eq_left (Nat.le_of_lt small)).symm
  next big => exact space.trans (Nat.min_eq_right (Nat.le_of_not_gt big)).symm

theorem refill_copy_grants {base : Word} {entry : Arm64.State} (opening : Opening base entry)
    (desc : DescriptorPlacement entry) (memory : UpdateMemory entry) (active : fill entry ≠ 0#64) :
    CopyGrants (refillStarted (described entry)) (refillCount entry) := by
  let front := described entry
  let start := refillStarted front
  let k := (fill entry).toNat
  let n := refillCount entry
  let dst := regionSlice (initialContext entry) (72 + k) n
  have kPos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro zero
    apply active
    exact BitVec.eq_of_toNat_eq zero
  have short : k < 128 := by
    change (fill entry).toNat < 128
    rw [fill_size]
    exact Nat.mod_lt _ (by decide)
  have left : n ≤ 128 - k := Nat.min_le_right _ _
  have fits : 72 + k + n ≤ (initialContext entry).bytes := by
    change 72 + k + n ≤ 200
    omega
  have view := described_replays opening desc
  have args := refill_effect front
  have src := args.source.trans view.source
  have dstAddr : start.readReg64 .x11 = dst.base := by
    rw [show start.readReg64 .x11 = _ from args.dest, view.context, view.fillCount]
    change entry.readReg64 .x0 + 72#64 + fill entry =
      entry.readReg64 .x0 + BitVec.ofNat 64 (72 + k)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 k = fill entry from BitVec.ofNat_toNat 64 _]
  have inputFit : n ≤ (messageCount entry).toNat := Nat.min_le_left _ _
  obtain ⟨_, run⟩ := view.path
  have stable : start.mem = front.mem := args.memory
  have valid := regionSlice_valid _ _ _ opening.ctxValid fits
  refine ⟨by omega, args.copy.trans (refill_count_word opening desc), ?_, ?_, ?_⟩
  · intro i
    rw [show start.readReg64 .x20 = _ from src, stable]
    have inside := caller_region_contains_offset (payloadRegion entry) memory.payloadValid i.val
      (Nat.lt_of_lt_of_le i.isLt inputFit)
    exact run.keepsReadable _ _ (memory.inputRead _ inside)
  · intro i
    rw [dstAddr, stable]
    have inside := caller_region_contains_offset dst valid i.val i.isLt
    exact run.keepsWritable _ _
      (memory.contextWrite _ (regionSlice_inside _ _ _ opening.ctxValid fits _ inside))
  · intro i
    rw [show start.readReg64 .x20 = _ from src, dstAddr]
    have inside := caller_region_contains_offset (payloadRegion entry) memory.payloadValid i.val
      (Nat.lt_of_lt_of_le i.isLt inputFit)
    apply caller_outside_delta dst valid
    intro overlap
    exact memory.contextPayload _ ⟨regionSlice_inside _ _ _ opening.ctxValid fits _ overlap, inside⟩

theorem refill_return_placement {base : Word} {entry : Arm64.State} (opening : Opening base entry)
    (desc : DescriptorPlacement entry) (memory : UpdateMemory entry) (active : fill entry ≠ 0#64) :
    ReturnPlacement entry (refillRouted (described entry) (refillCount entry)) := by
  let front := described entry
  let n := refillCount entry
  let k := (fill entry).toNat
  let dst := regionSlice (initialContext entry) (72 + k) n
  let start := refillStarted front
  let stop := refillRouted front n
  have pre := described_replays opening desc
  obtain ⟨_, run⟩ := pre.path
  have copy := refill_copy_grants opening desc memory active
  have moved := copyPrefix_effect start n copy n (Nat.le_refl n)
  have guard := seedCopyTest_effect (copyPrefix start n)
  have route := refill_gate_effect (refillCopied front n)
  have view := refill_view front n copy
  have args := refill_effect front
  have copyMem : stop.mem = (copyPrefix start n).mem := route.2.2.2.1.trans guard.memory
  have startMem : start.mem = front.mem := args.memory
  have aligned := subAligned entry.sp 112 (by have := opening.stackSpace; omega)
    (by decide) (beq_iff_eq.mp opening.aligned)
  have stack : stop.sp = entry.sp - 112#64 := view.stack.trans pre.stack
  have kBound : k < 128 := by
    change (fill entry).toNat < 128
    rw [fill_size]
    exact Nat.mod_lt _ (by decide)
  have nBound : n ≤ 128 - k := Nat.min_le_right _ _
  have fits : 72 + k + n ≤ (initialContext entry).bytes := by
    change 72 + k + n ≤ 200
    omega
  have valid := regionSlice_valid _ _ _ opening.ctxValid fits
  refine ⟨aligned, stack, ?_, ?_⟩
  · intro i
    rw [stack, copyMem]
    have readable := caller_region_read entry.mem (saveArea entry) opening.saveValid memory.savedRead
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)
    exact moved.read _ 8 (by rw [startMem]; exact run.keepsReadable _ _ readable)
  · intro i
    rw [stack, ← saved_words_described opening i]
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
    have out : ¬ dst.Contains p := fun hit =>
      opening.separateContext _ ⟨regionSlice_inside _ _ _ opening.ctxValid fits _ hit, inFrame⟩
    have away := caller_outside_delta dst valid p out
    have dest : front.readReg64 .x19 + 72#64 + front.readReg64 .x22 = dst.base := by
      rw [pre.context, pre.fillCount]
      change _ = entry.readReg64 .x0 + BitVec.ofNat 64 (72 + k)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 k = fill entry from BitVec.ofNat_toNat 64 _]
    exact view.outside p (by rw [dest]; exact away)

theorem partial_refill_from_regions {base : Word} {entry : Arm64.State} (opening : Opening base entry)
    (desc : DescriptorPlacement entry) (memory : UpdateMemory entry) (active : fill entry ≠ 0#64)
    (underfilled : (fill entry).toNat + (messageCount entry).toNat < 128)
    (fit : (oldCount entry).toNat + (messageCount entry).toNat < 2^64) :
    let n := (messageCount entry).toNat
    let out := finish (refillRouted (described entry) n)
    LinkedPath entry out ∧ OrdinaryABI entry out ∧
      (out.mem.read64 (entry.readReg64 .x0 + 64#64)).toNat = (oldCount entry).toNat + n ∧
      (∀ i : Fin n, out.mem.read8 (entry.readReg64 .x0 + 72#64 + fill entry + BitVec.ofNat 64 i.val) =
        entry.mem.read8 (messageStart entry + BitVec.ofNat 64 i.val)) ∧
      (∀ p, ¬ (saveArea entry).Contains p →
        8 ≤ (p - (entry.readReg64 .x0 + 64#64)).toNat →
        n ≤ (p - (entry.readReg64 .x0 + 72#64 + fill entry)).toNat → out.mem.cells p = entry.mem.cells p) := by
  have n : refillCount entry = (messageCount entry).toNat := Nat.min_eq_left (by omega)
  have copy := refill_copy_grants opening desc memory active
  have saved := refill_return_placement opening desc memory active
  rw [n] at copy saved
  obtain ⟨ran, abi, bytes, outside⟩ := partial_refill_returns opening desc active underfilled copy saved
  refine ⟨ran, abi, ?_, ?_, ?_⟩
  · have pre := described_replays opening desc
    have word : (finish (refillRouted (described entry) (messageCount entry).toNat)).mem.read64
        (entry.readReg64 .x0 + 64#64) = (described entry).mem.read64 (entry.readReg64 .x0 + 64#64) := by
      apply read64_eq_of_cells
      intro i
      let k := (fill entry).toNat
      let n := (messageCount entry).toNat
      let dst := regionSlice (initialContext entry) (72 + k) n
      let count := regionSlice (initialContext entry) 64 8
      let p := count.base + BitVec.ofNat 64 i.val
      have dstFits : 72 + k + n ≤ (initialContext entry).bytes := by
        change 72 + k + n ≤ 200
        change k + n < 128 at underfilled
        omega
      have countFits : 64 + 8 ≤ (initialContext entry).bytes := by change 72 ≤ 200; decide
      have countValid := regionSlice_valid _ _ _ opening.ctxValid countFits
      have inCount : count.Contains p := caller_region_contains_offset _ countValid i.val i.isLt
      have apart : count.Disjoint dst :=
        regionSlices_disjoint _ _ _ _ _ opening.ctxValid (by omega) dstFits
      have gap := caller_outside_delta dst (regionSlice_valid _ _ _ opening.ctxValid dstFits) p
        (fun h => apart p ⟨inCount, h⟩)
      have dest : entry.readReg64 .x0 + 72#64 + fill entry = dst.base := by
        change _ = entry.readReg64 .x0 + BitVec.ofNat 64 (72 + k)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 k = fill entry from BitVec.ofNat_toNat 64 _]
      apply outside
      rw [dest]
      exact gap
    rw [word, pre.total, BitVec.toNat_add, Nat.mod_eq_of_lt fit]
  · intro i
    have grant := original_payload_outside opening memory i
    exact (bytes i).trans
      (Crypto.ARM64.Imported.read8_of_cell _ (described_cells opening _ grant.1 grant.2))
  · intro p save count tail
    exact (outside p tail).trans (described_cells opening p save count)

end Crypto.SHA512Update.ARM64
