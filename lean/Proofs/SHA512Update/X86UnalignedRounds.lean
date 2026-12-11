import Proofs.SHA512Update.X86UnalignedAdmission

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)

def slowFrame (s : Cpu) := regionSlice (frameRegion s) 8 712
def hashRegion (s : Cpu) := regionSlice (contextRegion s) 0 64

theorem CallerMemory.slow_outside {base rights entry s message extent offset}
    (caller : CallerMemory base rights entry message extent) (g : SlowRegionSite base entry s message offset)
    (p : Val) (frame : ¬ (slowFrame entry).Contains p)
    (hash : ¬ (hashRegion entry).Contains p) (buffer : ¬ (bufferRegion entry).Contains p) :
    OutsideSlow s p := by
  let w := frameRegion entry
  let both := slowFrame entry
  have fit : 8 + 712 ≤ w.bytes := by change 720 ≤ 768; decide
  have valid := regionSlice_valid _ _ _ caller.frameValid fit
  have firstEq : regionSlice both 0 696 = regionSlice w 8 696 := by simp [w, both, slowFrame, regionSlice]
  have secondEq : regionSlice both 696 16 = regionSlice w 704 16 := by
    simp only [both, slowFrame, regionSlice, BitVec.add_assoc]
    rfl
  have off1 : ¬ (regionSlice w 8 696).Contains p := fun h =>
    frame (regionSlice_inside _ _ _ valid (by change 696 ≤ 712; decide) p (firstEq.symm ▸ h))
  have off2 : ¬ (regionSlice w 704 16).Contains p := fun h =>
    frame (regionSlice_inside _ _ _ valid (by change 712 ≤ 712; decide) p (secondEq.symm ▸ h))
  have frameBase : s.regs.get .rsp - 704#64 = (regionSlice w 8 696).base := by
    rw [g.stack]
    change _ = entry.regs.get .rsp - 768#64 + 8#64
    bv_omega
  have slotsBase : s.regs.get .rsp - 8#64 = (regionSlice w 704 16).base := by
    rw [g.stack]
    change _ = entry.regs.get .rsp - 768#64 + 704#64
    bv_omega
  have hashBase : s.regs.get .rbx = (hashRegion entry).base := by
    rw [g.context]
    exact (BitVec.add_zero _).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frameBase]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.frameValid (by change 704 ≤ 768; decide)) p off1
  · rw [slotsBase]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.frameValid (by change 720 ≤ 768; decide)) p off2
  · rw [hashBase]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ caller.contextValid (by change 64 ≤ 200; decide)) p hash
  · rw [g.context]
    exact caller_outside_delta _ (buffer_region_valid caller) p buffer

theorem CallerMemory.slow_descriptor_outside {base rights entry s message extent offset}
    (caller : CallerMemory base rights entry message extent) (g : SlowRegionSite base entry s message offset)
    (p : Val) (inside : (descriptorRegion entry extent).Contains p) : OutsideSlow s p :=
  caller.slow_outside g p
    (fun h => caller.frameDescriptor p ⟨regionSlice_inside _ _ _ caller.frameValid (by change 720 ≤ 768; decide) p h, inside⟩)
    (fun h => caller.contextDescriptor p ⟨regionSlice_inside _ _ _ caller.contextValid (by change 64 ≤ 200; decide) p h, inside⟩)
    (fun h => caller.contextDescriptor p ⟨caller.buffer_region_inside h, inside⟩)

theorem CallerMemory.slow_scratch {base rights entry s message extent offset}
    (caller : CallerMemory base rights entry message extent) (g : SlowRegionSite base entry s message offset) : SlowMemory s := by
  refine ⟨?_⟩
  intro i fit
  rw [g.context, g.stack]
  let slot := regionSlice (frameRegion entry) 704 16
  have baseEq : entry.regs.get .rsp - 56#64 - 8#64 = slot.base := by
    change _ = entry.regs.get .rsp - 768#64 + 704#64
    bv_omega
  rw [baseEq]
  have sf : 704 + 16 ≤ (frameRegion entry).bytes := by change 720 ≤ 768; decide
  exact caller_outside_delta slot (regionSlice_valid _ _ _ caller.frameValid sf) _
    (fun h => caller.contextFrame _ ⟨caller_region_contains_offset _ caller.contextValid i fit,
      regionSlice_inside _ _ _ caller.frameValid sf _ h⟩)

theorem CallerMemory.slow_image_outside {base rights entry s message extent offset}
    (caller : CallerMemory base rights entry message extent) (g : SlowRegionSite base entry s message offset)
    (p : Val) (inside : (codeRegion base).Contains p) : OutsideSlow s p :=
  caller.slow_outside g p
    (fun h => caller.frameCode p ⟨regionSlice_inside _ _ _ caller.frameValid (by change 720 ≤ 768; decide) p h, inside⟩)
    (fun h => caller.contextCode p ⟨regionSlice_inside _ _ _ caller.contextValid (by change 64 ≤ 200; decide) p h, inside⟩)
    (fun h => caller.contextCode p ⟨caller.buffer_region_inside h, inside⟩)

theorem CallerMemory.slow_site_next {base rights entry s message extent offset}
    (caller : CallerMemory base rights entry message extent) (g : SlowRegionSite base entry s message offset)
    (round : SlowRound (base - 176#64) rights s) :
    SlowRegionSite base entry (slowNext s) message (offset + 128) := by
  have h := slow_control_effect round
  have image (p : Val) (inside : (codeRegion base).Contains p) :
      (slowNext s).mem.read p = entry.mem.read p :=
    (slow_round_outside round p (caller.slow_image_outside g p inside).frame
      (caller.slow_image_outside g p inside).scratch (caller.slow_image_outside g p inside).chain
      (caller.slow_image_outside g p inside).buffer).trans (g.image p inside)
  refine ⟨h.pc.trans g.pc, h.live, ?_, h.stack.trans g.stack, h.context.trans g.context, ?_, image⟩
  · intro i fit
    have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
    exact (congrArg UInt8.ofBitVec (image _ (caller_region_contains_offset _ caller.codeValid i
      (by change i < 2384; omega)))).trans (caller.updateCode i fit)
  · rw [h.source, g.source, BitVec.add_assoc, ← show BitVec.ofNat 64 128 = 128#64 from rfl,
      ← BitVec.ofNat_add, Nat.add_assoc]

def slowRefillStart (s : Cpu) := refillBlockStart s (refillCount s)
def slowRefillStop (s : Cpu) := slowRounds (slowRefillStart s) (refillDirectCount s).toNat

structure SlowRefillRounds (base : Val) (rights : Authority) (entry : Cpu) (message : Crypto.Reference.ByteList) : Prop where
  advance : RefillAdvance base rights entry
  site : ∀ i ≤ (refillDirectCount entry).toNat,
    SlowRegionSite base entry (slowRounds (slowRefillStart entry) i) message (refillCount entry + 128 * i)
  length : ∀ i ≤ (refillDirectCount entry).toNat,
    ((slowRounds (slowRefillStart entry) i).regs.get .r12).toNat = (refillRemaining entry).toNat - 128 * i
  rounds : ∀ i < (refillDirectCount entry).toNat,
    SlowRound (base - 176#64) rights (slowRounds (slowRefillStart entry) i)

set_option maxRecDepth 8192 in
theorem CallerMemory.unaligned_rounds {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat)
    (unaligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 ≠ 0#64) :
    SlowRefillRounds base rights s message := by
  let r := slowRefillStart s
  let q := (refillDirectCount s).toNat
  let k := refillCount s
  have gx := caller.refill_advance active enough
  have total := refillLength_partition s
  rw [caller.payload_count] at total
  change k + 128 * q + refillResidual s = message.bytes.size at total
  have max : 128 * q ≤ (refillRemaining s).toNat := by
    rw [show q = _ from refillDirectCount_nat s]
    omega
  have initial : SlowRegionSite base s r message k := by
    refine ⟨gx.pc.trans (congrArg (base + ·) (if_neg unaligned)), gx.live, gx.text, gx.stack, gx.context, ?_, ?_⟩
    · rw [show r.regs.get .rbp = _ from gx.source, caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add]
    · intro p inside
      obtain ⟨df, _, _⟩ := caller.refill_context_geometry
      have noCtx : ¬ (contextRegion s).Contains p := fun h => caller.contextCode p ⟨h, inside⟩
      have noFrame : ¬ (frameRegion s).Contains p := fun h => caller.frameCode p ⟨h, inside⟩
      exact (gx.preserves p (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid df p h))
        (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid (by change 720 ≤ 768; decide) p h))
        (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid (by change 64 ≤ 200; decide) p h))).trans
        (described_bytes caller.opening p (caller.save_away p noFrame) (caller.count_away p noCtx))
  have all (i : Nat) (hi : i ≤ q) :
      SlowRegionSite base s (slowRounds r i) message (k + 128 * i) ∧
      ((slowRounds r i).regs.get .r12).toNat = (refillRemaining s).toNat - 128 * i := by
    induction i with
    | zero =>
      change SlowRegionSite base s r message (k + 128 * 0) ∧ (r.regs.get .r12).toNat = (refillRemaining s).toNat - 128 * 0
      simpa only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] using And.intro initial (congrArg BitVec.toNat gx.length)
    | succ i ih =>
      let u := slowRounds r i
      obtain ⟨site, length⟩ := ih (by omega)
      have len : 128 ≤ (u.regs.get .r12).toNat := by
        change 128 ≤ ((slowRounds r i).regs.get .r12).toNat
        rw [length]
        omega
      have round := caller.slow_round_admission site len (by omega)
      have site' := caller.slow_site_next site round
      have fx := slow_control_effect round
      refine ⟨?_, ?_⟩
      · change SlowRegionSite base s (slowNext u) message (k + 128 * (i + 1))
        rw [show k + 128 * (i + 1) = k + 128 * i + 128 by omega]
        exact site'
      · change ((slowNext u).regs.get .r12).toNat = _
        rw [fx.remaining, BitVec.toNat_sub_of_le (by exact len), length]
        change (refillRemaining s).toNat - 128 * i - 128 = _
        omega
  refine ⟨gx, fun i h => (all i h).1, fun i h => (all i h).2, ?_⟩
  intro i hi
  have together := all i (by omega)
  apply caller.slow_round_admission together.1
  · rw [together.2]
    omega
  · omega

end Crypto.SHA512Update.X86_64
