import Proofs.SHA512Update.RISCV64RefillAdmission
import Proofs.SHA512Update.RISCV64ReturnAdmission

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (savedBase PublicFlow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)

def afterRefill (s : CPU) := refillRouted (described s) (refillCount s)

structure RefillResult (base : Addr) (s : CPU) (message : Crypto.Reference.ByteList) (extent : Nat) : Prop where
  replay : BorrowedPhase (updateScope base s extent).protected s (afterRefill s)
  effect : RefillCopyResult (described s) (afterRefill s) (refillCount s)
  pc : (afterRefill s).pc = base +
    (if ((fill s).toNat + refillCount s) < 128 then 190#64 else 114#64)
  oldFill : (fill s).toNat < 128
  endFit : (fill s).toNat + refillCount s ≤ 128
  takeFit : refillCount s ≤ message.bytes.size
  remaining : ((afterRefill s).reg 18#5).toNat = message.bytes.size - refillCount s
  frame : (afterRefill s).reg 2#5 = s.reg 2#5 - 112#64
  saved : ∀ i : Fin 13, (afterRefill s).mem.read64
    ((afterRefill s).reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register
  stable : ∀ p, ¬ (regionSlice (contextRegion s) (72 + (fill s).toNat) (refillCount s)).Contains p →
    (afterRefill s).mem.cells p = (described s).mem.cells p
  copied : ∀ i : Fin (refillCount s), (afterRefill s).mem.read8
    (s.reg 10#5 + 72#64 + fill s + BitVec.ofNat 64 i.val) = message.bytes[i.val]!.toBitVec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] refillRouted refillCount described opened in
theorem CallerMemory.refill_result {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64) :
    RefillResult base s message extent := by
  let t := described s
  let n := refillCount s
  let stage := afterRefill s
  let dst := regionSlice (contextRegion s) (72 + (fill s).toNat) n
  let plan := c.refill_plan active
  obtain ⟨front, frontEffect⟩ := described_replays (scope := updateScope base s extent) c.opening
  obtain ⟨_, frontPath⟩ := BorrowedPhase.fromPoly (front c.permissions)
  have flow : PublicFlow refillKnown t t := ⟨rfl, fun _ _ => rfl⟩
  have rights := c.permissions.preserved frontPath.permissions
  obtain ⟨_, middle, _, _⟩ := refill_routed_matched plan plan rights rights flow
  obtain ⟨fx, pc⟩ := refill_routed_effect plan
  change RefillCopyResult t stage n at fx
  change stage.pc = _ at pc
  have roomEq := c.refill_counts
  have oldFill : (fill s).toNat < 128 := fill_size s ▸ Nat.mod_lt _ (by decide)
  have room : n ≤ 128 - (fill s).toNat := by change refillCount s ≤ _; rw [roomEq]; exact Nat.min_le_right _ _
  have endFit : (fill s).toNat + n ≤ 128 := by omega
  have takeFit : n ≤ message.bytes.size := by
    change refillCount s ≤ _
    rw [roomEq, c.payload_count]
    exact Nat.min_le_left _ _
  have remain : (stage.reg 18#5).toNat = message.bytes.size - n := by
    have bounded : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [fx.remaining, frontEffect.remaining, BitVec.toNat_sub_of_le, bounded, c.payload_count]
    change (BitVec.ofNat 64 n).toNat ≤ (messageCount s).toNat
    rw [bounded, c.payload_count]
    exact takeFit
  have pc' : stage.pc = base + (if (fill s).toNat + n < 128 then 190#64 else 114#64) := by
    rw [pc, frontEffect.filled, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
      Nat.mod_eq_of_lt (by omega : (fill s).toNat + n < 2^64)]
  have sp := fx.stack.trans frontEffect.stack
  have df : 72 + (fill s).toNat + n ≤ (contextRegion s).bytes := by change _ ≤ 200; omega
  have dstBase : t.reg 8#5 + 72#64 + t.reg 19#5 = dst.base := by
    rw [frontEffect.context, frontEffect.filled, BitVec.add_assoc,
      ← show BitVec.ofNat 64 (fill s).toNat = fill s from BitVec.ofNat_toNat 64 _, ← BitVec.ofNat_add]
    rfl
  have keep (p : Addr) (away : ¬ dst.Contains p) : stage.mem.cells p = t.mem.cells p :=
    fx.outside p (by rw [dstBase]; exact caller_outside_delta dst (regionSlice_valid _ _ _ c.context_valid df) p away)
  refine ⟨⟨_, frontPath.append middle⟩, fx, pc', oldFill, endFit, takeFit, remain, sp, ?_, keep, ?_⟩
  · intro i
    rw [sp, ← c.saved_word i]
    apply read64_eq_of_cells
    intro j
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have atFrame : (stackRegion s).Contains p := by
      have split : savedBase s = (stackRegion s).base + BitVec.ofNat 64 752 := by
        change s.reg 2#5 - 112#64 = s.reg 2#5 - 864#64 + 752#64
        bv_omega
      change (stackRegion s).Contains (savedBase s + _ + _)
      rw [split, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.stack_valid _
        (by change 752 + (8 * i.val + j.val) < 864; have := i.isLt; have := j.isLt; omega)
    exact keep p (fun h => c.contextStack p ⟨regionSlice_inside _ _ _ c.context_valid df p h, atFrame⟩)
  · intro i
    have data := fx.copied i.val i.isLt
    rw [frontEffect.context, frontEffect.filled, frontEffect.source, c.payload_source,
      BitVec.add_assoc (s.reg 11#5), ← BitVec.ofNat_add] at data
    let p := s.reg 11#5 + BitVec.ofNat 64 (message.offset + i.val)
    have source : (descriptorRegion s extent).Contains p :=
      caller_region_contains_offset _ c.descriptor_valid _ (by
        change message.offset + i.val < extent
        have := i.isLt
        have offset := c.layout.2.2.1
        have bytes := c.layout.2.2.2
        have fits := c.fits
        omega)
    exact data.trans ((read8_of_cell p (described_cells c.opening p
      (c.save_gap p (fun h => c.stackDescriptor p ⟨h, source⟩))
      (c.count_gap p (fun h => c.contextDescriptor p ⟨h, source⟩)))).trans
      (c.encoded.bytes ⟨i.val, i.isLt.trans_le takeFit⟩))

end Crypto.SHA512Update.RISCV64
