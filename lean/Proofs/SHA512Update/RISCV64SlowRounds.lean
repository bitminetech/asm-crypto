import Proofs.SHA512Update.RISCV64FinishFilled
import Proofs.SHA512Update.RISCV64SlowAdmission
import Proofs.SHA512Update.RISCV64UnalignedReference

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.Reference.SHA512Update (segmentBytes payload_blocks_by_copy)
open Crypto.Reference.SHA512Blocks (readBlocks)
open Crypto.ChaCha20 (readBytes)

set_option maxRecDepth 8192 in
attribute [local irreducible] filledStage described opened in
theorem CallerMemory.slow_rounds_admission {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size)
    (unaligned : (s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)) &&& 7#64 ≠ 0#64)
    (n : Nat) (size : n ≤ (filledCount s).toNat) :
    (∀ i < n, SlowRound base (slowRounds (filledStage s) i)) ∧
      BorrowedPhase (updateScope base s extent).protected s (slowRounds (filledStage s) n) := by
  let front := c.filled_result active enough
  have cursor : (filledStage s).pc = base + 222#64 := front.pc.trans (congrArg (base + ·) (if_neg unaligned))
  have party := c.filled_partition active enough
  induction n with
  | zero => exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim, front.replay⟩
  | succ n ih =>
    let stage := slowRounds (filledStage s) n
    obtain ⟨prior, _, path⟩ := ih (by omega)
    obtain ⟨source, length, ctx, sp, pc, _⟩ := slow_rounds_controls n prior
    have enoughLeft : 128 ≤ (stage.reg 18#5).toNat := by
      change 128 ≤ ((slowRounds (filledStage s) n).reg 18#5).toNat
      rw [length]
      have bounded : 128 * (filledCount s).toNat ≤ ((filledStage s).reg 18#5).toNat := by
        rw [filledCount_nat]
        omega
      omega
    let index := refillCount s + 128 * n
    have g : SlowSite base s stage message index := by
      refine ⟨pc.trans cursor, ctx.trans front.context, sp.trans front.frame, ?_, enoughLeft, ?_⟩
      · change (slowRounds (filledStage s) n).reg 9#5 = _
        rw [source, front.source, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      · have bytes : filledBytes s = 128 * (filledCount s).toNat := rfl
        change refillCount s + 128 * n + 128 ≤ message.bytes.size
        omega
    have round := c.slow_admission g path
    have rights := c.permissions.preserved path.permissions
    have same : PublicFlow slowKnown stage stage := ⟨rfl, fun _ _ => rfl⟩
    obtain ⟨_, advance, _, _⟩ := slow_round_matched round round rights rights same
    exact ⟨fun i hi => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with small | equal
      · exact prior i small
      · exact equal.symm ▸ round,
      ⟨_, path.append advance⟩⟩

theorem CallerMemory.filled_outside {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size) (p : Addr)
    (noFrame : ¬ (regionSlice (stackRegion s) 0 752).Contains p)
    (noSlot : ¬ (regionSlice (stackRegion s) 856 8).Contains p)
    (noHash : ¬ (regionSlice (contextRegion s) 0 64).Contains p)
    (noBuffer : ¬ (regionSlice (contextRegion s) 72 128).Contains p) :
    OutsideSlow (filledStage s) p := by
  let front := c.filled_result active enough
  have frame : (filledStage s).reg 2#5 - 752#64 = (regionSlice (stackRegion s) 0 752).base := by
    rw [front.frame]
    change s.reg 2#5 - 112#64 - 752#64 = s.reg 2#5 - 864#64 + 0#64
    bv_omega
  have slot : (filledStage s).reg 2#5 + 104#64 = (regionSlice (stackRegion s) 856 8).base := by
    rw [front.frame]
    change s.reg 2#5 - 112#64 + 104#64 = s.reg 2#5 - 864#64 + 856#64
    bv_omega
  have hash : (filledStage s).reg 8#5 = (regionSlice (contextRegion s) 0 64).base :=
    front.context.trans (BitVec.add_zero _).symm
  have buffer : (filledStage s).reg 8#5 + 72#64 = (regionSlice (contextRegion s) 72 128).base :=
    congrArg (· + 72#64) front.context
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [frame]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ c.stack_valid (by change 752 ≤ 864; decide)) p noFrame
  · rw [slot]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ c.stack_valid (by change 864 ≤ 864; decide)) p noSlot
  · rw [hash]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ c.context_valid (by change 64 ≤ 200; decide)) p noHash
  · rw [buffer]
    exact caller_outside_delta _ (regionSlice_valid _ _ _ c.context_valid (by change 200 ≤ 200; decide)) p noBuffer

theorem CallerMemory.filled_descriptor {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size) (p : Addr)
    (h : (descriptorRegion s extent).Contains p) :
    OutsideSlow (filledStage s) p ∧ (filledStage s).mem.cells p = s.mem.cells p := by
  have offCtx : ¬ (contextRegion s).Contains p := fun a => c.contextDescriptor p ⟨a, h⟩
  have offStack : ¬ (stackRegion s).Contains p := fun a => c.stackDescriptor p ⟨a, h⟩
  have f : ¬ (regionSlice (stackRegion s) 0 752).Contains p :=
    fun a => offStack (regionSlice_inside _ _ _ c.stack_valid (by change 752 ≤ 864; decide) p a)
  have n : ¬ (regionSlice (stackRegion s) 856 8).Contains p :=
    fun a => offStack (regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p a)
  have hash : ¬ (regionSlice (contextRegion s) 0 64).Contains p :=
    fun a => offCtx (regionSlice_inside _ _ _ c.context_valid (by change 64 ≤ 200; decide) p a)
  have buffer : ¬ (regionSlice (contextRegion s) 72 128).Contains p :=
    fun a => offCtx (regionSlice_inside _ _ _ c.context_valid (by change 200 ≤ 200; decide) p a)
  exact ⟨c.filled_outside active enough p f n hash buffer,
    (c.filled_preserves active enough p f n hash buffer).trans
      (described_cells c.opening p (c.save_gap p offStack) (c.count_gap p offCtx))⟩

theorem CallerMemory.filled_scratch {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size) :
    SlowMemory (filledStage s) := by
  let front := c.filled_result active enough
  constructor
  intro i hi
  have slot : (filledStage s).reg 2#5 + 104#64 = (regionSlice (stackRegion s) 856 8).base := by
    rw [front.frame]
    change s.reg 2#5 - 112#64 + 104#64 = s.reg 2#5 - 864#64 + 856#64
    bv_omega
  rw [front.context, slot]
  let p := s.reg 10#5 + BitVec.ofNat 64 i
  have h : (contextRegion s).Contains p := caller_region_contains_offset _ c.context_valid i hi
  exact caller_outside_delta _ (regionSlice_valid _ _ _ c.stack_valid (by change 864 ≤ 864; decide)) p
    (fun a => c.contextStack p ⟨h, regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p a⟩)

theorem CallerMemory.filled_payload_byte {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size) (i : Nat) (hi : i < (filledCount s).toNat)
    (j : Fin 128) :
    let p := (filledStage s).reg 9#5 + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j.val
    OutsideSlow (filledStage s) p ∧
      (filledStage s).mem.read8 p = message.bytes.data[refillCount s + 128 * i + j.val]!.toBitVec := by
  let x := refillCount s + 128 * i + j.val
  let p := s.reg 11#5 + BitVec.ofNat 64 (message.offset + x)
  have part := c.filled_partition active enough
  have hx : x < message.bytes.size := by
    have := j.isLt
    change refillCount s + 128 * i + j.val < _
    change refillCount s + 128 * (filledCount s).toNat + filledResidual s = _ at part
    omega
  have h : (descriptorRegion s extent).Contains p := by
    apply caller_region_contains_offset _ c.descriptor_valid
    change message.offset + x < extent
    have a := c.layout.2.2.1
    have b := c.layout.2.2.2
    have f := c.fits
    omega
  have same : (filledStage s).reg 9#5 + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j.val = p := by
    rw [(c.filled_result active enough).source, BitVec.add_assoc, ← BitVec.ofNat_add,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold p x
    simp only [Nat.add_assoc]
  dsimp only
  rw [same]
  obtain ⟨outside, preserve⟩ := c.filled_descriptor active enough p h
  refine ⟨outside, (read8_of_cell p preserve).trans ?_⟩
  have byte := c.encoded.bytes ⟨x, hx⟩
  change s.mem.read8 p = message.bytes[x]!.toBitVec at byte
  change _ = message.bytes.data[x]!.toBitVec
  rw [getElem!_pos message.bytes x hx] at byte
  rw [getElem!_pos message.bytes.data x hx]
  exact byte

set_option maxRecDepth 8192 in
attribute [local irreducible] segmentBytes in
theorem CallerMemory.filled_blocks {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size) :
    slowBlocks (filledStage s) (filledCount s).toNat =
      readBlocks (segmentBytes message.bytes.data (refillCount s) (filledBytes s)).toArray (filledCount s).toNat := by
  rw [show filledBytes s = 128 * (filledCount s).toNat from rfl, ← payload_blocks_by_copy]
  unfold slowBlocks
  apply List.flatMap_congr
  intro i hi
  have h : i < (filledCount s).toNat := List.mem_range.mp hi
  apply congrArg (fun b : Vector UInt8 128 => readBlocks b.toArray 1)
  apply Vector.ext
  intro j hj
  apply UInt8.toBitVec_inj.mp
  have ref : (segmentBytes message.bytes.data (refillCount s + 128 * i) 128)[j] =
      message.bytes.data[refillCount s + 128 * i + j]! := by
    simp only [segmentBytes, Vector.getElem_ofFn]
  refine Eq.trans ?_ (congrArg UInt8.toBitVec ref).symm
  simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  exact (c.filled_payload_byte active enough i h ⟨j, hj⟩).2

end Crypto.SHA512Update.RISCV64
