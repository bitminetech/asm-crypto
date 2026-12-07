import Proofs.SHA512Final.RISCV64Geometry
import Proofs.SHA512Blocks.RISCV64OrdinarySelectedState

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512OneShot.RISCV64 (runZeroPad_result paddingPrefix_effect)
open Crypto.ARM64.Imported (allPerm_true_iff cells_write8_outside address_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase CallerText forwardEven segmentFromLoadedText)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks.RISCV64.Caller (paddedState padInstructions chooseShort_data chooseShortCode
  chooseShortImage selected chooseShort_checked chooseShort_bound chooseEffect)

def padDone (s : CPU) (input : Input) := paddedState (seedFinalizeEntered s) input.count.toNat

structure PaddedView (base : Addr) (s : CPU) (input : Input) : Prop where
  pc : (padDone s input).pc = base + 78#64
  context : (padDone s input).reg 8#5 = s.reg 10#5
  digest : (padDone s input).reg 9#5 = s.reg 11#5
  stack : (padDone s input).reg 2#5 = s.reg 2#5 - 112#64
  buffer : (padDone s input).reg 18#5 = s.reg 10#5 + 72#64
  count : (padDone s input).mem.read64 ((padDone s input).reg 8#5 + 64#64) = input.count

private theorem countNotInBuffer (ctx : Addr) (j : Fin 8) :
    128 ≤ (ctx + 64#64 + BitVec.ofNat 64 j.val - (ctx + 72#64)).toNat := by
  have move : ctx + 64#64 + BitVec.ofNat 64 j.val - (ctx + 72#64) =
      (64#64 + BitVec.ofNat 64 j.val) - 72#64 := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.add_assoc]
    calc
      ctx + (64#64 + BitVec.ofNat 64 j.val) =
          ctx + ((64#64 + BitVec.ofNat 64 j.val - 72#64) + 72#64) := by rw [BitVec.sub_add_cancel]
      _ = _ := by ac_rfl
  rw [move]
  exact (show ∀ j : Fin 8, 128 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3400000 in
theorem padded_view {base root input} (entry : PaddingEntry base root input) : PaddedView base root input := by
  let s := seedFinalizeEntered root
  let start := execute seedFinalPrefix s
  let n := input.count.toNat
  let index := n % 128 + 1
  let count := padInstructions n
  let mid := runSeedZeroPad start count
  let stop := padDone root input
  have marked := markGeometry root
  have atEntry : s.pc = base + 28#64 := marked.1.trans (congrArg (· + 28#64) entry.pc)
  have write := paddingPrefix_effect s input.count (marker_count entry.toMarkerEntry)
  have fit : n % 128 < 128 := Nat.mod_lt _ (by decide)
  have total : index + count = 128 := by dsimp only [index, count, padInstructions]; omega
  have first : start.reg 5#5 = BitVec.ofNat 64 index := by
    rw [show start.reg 5#5 = _ from write.index, byteCountMask, BitVec.ofNat_add]
  have pad := runZeroPad_result start index 128 count first write.limit total.le (by decide)
  have testReg : mid.reg 5#5 = 128#64 := pad.index.trans (congrArg (BitVec.ofNat 64) total)
  have testLimit : mid.reg 28#5 = 128#64 := pad.limit.trans write.limit
  have finalGuard : stop = mid.advance 16 := seedPadGuard_done mid testReg testLimit
  have context : stop.reg 8#5 = s.reg 10#5 := by
    rw [finalGuard, Crypto.RISCV64.reg_advance]
    exact pad.context.trans write.context
  have memory : stop.mem = mid.mem := (congrArg CPU.mem finalGuard).trans (Crypto.RISCV64.memory_advance mid 16)
  have keepRead : stop.mem.read64 (s.reg 10#5 + 64#64) = s.mem.read64 (s.reg 10#5 + 64#64) := by
    apply read64_eq_of_cells
    intro i
    let p := s.reg 10#5 + 64#64 + BitVec.ofNat 64 i.val
    have far := countNotInBuffer (s.reg 10#5) i
    have away : index + count ≤ (p - start.reg 18#5).toNat := by rw [total, write.buffer]; exact far
    have outside : p ≠ seedBuffer s + (input.count &&& 127#64) := by
      intro h
      have fits := far
      change 128 ≤ (p - seedBuffer s).toNat at fits
      rw [h, address_delta, byteCountMask, BitVec.toNat_ofNat] at fits
      have hsmall : n % 128 < 2^64 := by omega
      rw [Nat.mod_eq_of_lt hsmall] at fits
      omega
    exact (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans
      ((pad.outside p (.inr away)).trans ((congrArg (fun m : Arm64.Memory => m.cells p) write.memory).trans
        (cells_write8_outside _ _ _ _ outside)))
  refine ⟨?_, context.trans marked.2.1, ?_, ?_, ?_,
    (congrArg (fun p => stop.mem.read64 (p + 64#64)) context).trans (keepRead.trans (marker_count entry.toMarkerEntry))⟩
  · change stop.pc = _
    rw [finalGuard, Crypto.RISCV64.pc_advance, show mid.pc = _ from pad.pc, show start.pc = _ from write.cursor,
      atEntry, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change stop.reg 9#5 = _
    rw [finalGuard, Crypto.RISCV64.reg_advance]
    exact pad.output.trans (write.output.trans marked.2.2.1)
  · change stop.reg 2#5 = _
    rw [finalGuard, Crypto.RISCV64.reg_advance]
    exact pad.stack.trans (write.stack.trans marked.2.2.2)
  · change stop.reg 18#5 = _
    rw [finalGuard, Crypto.RISCV64.reg_advance]
    exact pad.buffer.trans (write.buffer.trans (congrArg (· + 72#64) marked.2.1))

set_option maxRecDepth 16384 in
noncomputable def choose_padding {base s input} (entry : PaddingEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    Part chooseShortImage chooseShortCode (padDone s input) := by
  let out := padDone s input
  have view := padded_view entry
  obtain ⟨_, path⟩ := padding_replays entry scope permissions
  let text := (Classical.choice entry.text).native path
  have address : out.reg 8#5 + 64#64 = s.reg 10#5 + 64#64 := congrArg (· + 64#64) view.context
  have align : (out.reg 8#5 + 64#64).toNat % 8 = 0 := by
    rw [address]
    exact aligned_add _ _ entry.contextAligned (by decide)
  have grant (e : Access) (hit : e ∈ dataEvents chooseShortCode out) :
      e.permitted out.mem = true ∧ RAMWindow e.span.1 e.span.2 := by
    rw [chooseShort_data, List.mem_singleton] at hit
    subst e
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨align, ?_⟩, ?_⟩
    · rw [address]
      exact path.keepsRead _ _ entry.countRead
    · simpa only [Access.span, Width.bytes, address] using entry.countRAM
  have split : final.take 29 ++ chooseShortImage ++ final.drop 33 = final := by decide +kernel
  have even : out.pc.toNat % 2 = 0 := by
    rw [view.pc]
    exact forwardEven base 78 entry.aligned (by decide)
  exact segmentFromLoadedText base (final.take 29) chooseShortImage (final.drop 33) chooseShortCode
    view.pc even (by rw [split]; exact text.loaded) (byteLength final + 2) text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (grant e h).1) (fun e h => (grant e h).2)

def chosen (s : CPU) (input : Input) := selected (seedFinalizeEntered s) input.count.toNat

set_option maxRecDepth 16384 in
theorem selection_replays {base s input} (entry : PaddingEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (chosen s input) := by
  obtain ⟨head, padded⟩ := padding_replays entry scope permissions
  have choice : ScopedSeedPhase scope (padDone s input) (chosen s input) :=
    ScopedSeedPhase.segment (choose_padding entry scope permissions) chooseShort_checked.1 chooseShort_checked.2 chooseShort_bound
  obtain ⟨tail, chosen⟩ := BorrowedPhase.fromSeed choice (permissions.preserved padded.permissions)
  exact ⟨head ++ tail, padded.append chosen⟩

structure Selection (base : Addr) (s : CPU) (input : Input) : Prop where
  pc : (chosen s input).pc = base + (if input.count.toNat % 128 < 112 then 128#64 else 94#64)
  context : (chosen s input).reg 8#5 = s.reg 10#5
  digest : (chosen s input).reg 9#5 = s.reg 11#5
  stack : (chosen s input).reg 2#5 = s.reg 2#5 - 112#64
  buffer : (chosen s input).reg 18#5 = s.reg 10#5 + 72#64
  count : (chosen s input).mem.read64 ((chosen s input).reg 8#5 + 64#64) = input.count

set_option maxRecDepth 16384 in
theorem selection_view {base s input} (entry : PaddingEntry base s input) : Selection base s input := by
  let pad := padDone s input
  let out := chosen s input
  have before := padded_view entry
  have effect := chooseEffect pad input.count before.count
  have count : out.mem.read64 (out.reg 8#5 + 64#64) = input.count := by
    rw [show out.mem = _ from effect.2.1, show out.reg 8#5 = _ from effect.2.2.2.1]
    exact before.count
  refine ⟨?_, effect.2.2.2.1.trans before.context, effect.2.2.2.2.1.trans before.digest,
    effect.2.2.1.trans before.stack, effect.2.2.2.2.2.trans before.buffer, count⟩
  have fit := Nat.mod_lt input.count.toNat (by decide : 0 < 128)
  change out.pc = _
  rw [show out.pc = _ from effect.1, show pad.pc = _ from before.pc, byteCountMask, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (fit.trans (by decide : 128 < 2^64)), BitVec.add_assoc]
  split <;> rfl

end Crypto.SHA512Final.RISCV64
