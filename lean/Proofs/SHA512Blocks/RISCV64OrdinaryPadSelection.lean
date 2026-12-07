import Proofs.SHA512Blocks.RISCV64OrdinaryFinalPadding

namespace Crypto.SHA512Blocks.RISCV64.Caller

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

abbrev padDone {base : Addr} (c : Invocation base) := paddedState (markEntry c) c.message.bytes.size

structure PaddedView {base : Addr} (c : Invocation base) : Prop where
  pc : (padDone c).pc = base + 464#64 + 78#64
  context : (padDone c).reg 8#5 = c.view.reg 2#5 - 320#64
  digest : (padDone c).reg 9#5 = c.view.reg 11#5
  stack : (padDone c).reg 2#5 = c.view.reg 2#5 - 432#64
  buffer : (padDone c).reg 18#5 = c.view.reg 2#5 - 320#64 + 72#64
  count : (padDone c).mem.read64 ((padDone c).reg 8#5 + 64#64) = BitVec.ofNat 64 c.message.bytes.size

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
theorem ordinaryPaddedView {base : Addr} (c : Invocation base) : PaddedView c := by
  let s := markEntry c
  let start := execute seedFinalPrefix s
  let n := c.message.bytes.size
  let index := n % 128 + 1
  let count := padInstructions n
  let mid := runSeedZeroPad start count
  let stop := padDone c
  have marked := markEntryGeometry c
  have write := paddingPrefix_effect s (BitVec.ofNat 64 n) (ordinaryFinalCount c)
  have fit : n % 128 < 128 := Nat.mod_lt _ (by decide)
  have total : index + count = 128 := by dsimp only [index, count, padInstructions]; omega
  have first : start.reg 5#5 = BitVec.ofNat 64 index := by
    rw [show start.reg 5#5 = _ from write.index, countMask, BitVec.ofNat_add]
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
    have outside : p ≠ seedBuffer s + (BitVec.ofNat 64 n &&& 127#64) := by
      intro h
      have fits := far
      change 128 ≤ (p - seedBuffer s).toNat at fits
      rw [h, address_delta, countMask, BitVec.toNat_ofNat] at fits
      have hsmall : n % 128 < 2^64 := by omega
      rw [Nat.mod_eq_of_lt hsmall] at fits
      omega
    exact (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans
      ((pad.outside p (.inr away)).trans ((congrArg (fun m : Arm64.Memory => m.cells p) write.memory).trans
        (cells_write8_outside _ _ _ _ outside)))
  refine ⟨?_, context.trans marked.2.1, ?_, ?_, ?_,
    (congrArg (fun p => stop.mem.read64 (p + 64#64)) context).trans (keepRead.trans (ordinaryFinalCount c))⟩
  · change stop.pc = _
    rw [finalGuard, Crypto.RISCV64.pc_advance, show mid.pc = _ from pad.pc, show start.pc = _ from write.cursor,
      marked.1, BitVec.add_assoc, BitVec.add_assoc]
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
theorem chooseShort_data (s : CPU) :
    dataEvents chooseShortCode s = [.read (s.reg 8#5 + 64#64) .double] := by
  simp (config := {decide := true}) [chooseShortCode, seedFinalChooseBlockAt, seedFinalChooseBlock, dataEvents,
    Crypto.SHA512Block.RISCV64.scalar, Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses]

set_option maxRecDepth 16384 in
noncomputable def ordinaryChoosePadding {base : Addr} (c : Invocation base) :
    Part chooseShortImage chooseShortCode (padDone c) := by
  let s := padDone c
  have view := ordinaryPaddedView c
  have code := c.codeSlice final 464 (byteLength final + 2) (by decide +kernel) (by decide +kernel)
    (by omega) c.caller.code.finalCode
  have loaded : Nonempty (CallerText final (base + 464#64) (byteLength final + 2) s) := by
    obtain ⟨_, path⟩ := ordinaryPadded_borrowed c
    exact ⟨code.native path⟩
  let text := Classical.choice loaded
  let slot := regionSlice c.memory.frame 928 8
  have fits : 928 + 8 ≤ c.memory.frame.bytes := by change 928 + 8 ≤ 1184; decide
  have valid := regionSlice_valid c.memory.frame 928 8 c.caller.memory.frameValid fits
  have inside (p : Addr) (h : slot.Contains p) : c.memory.frame.Contains p :=
    regionSlice_inside c.memory.frame 928 8 c.caller.memory.frameValid fits p h
  have input := c.spanRead slot valid (fun p h => .inr (.inr (.inl (inside p h))))
  have ram := c.spanRAM slot valid (by decide : 0 < 8) (fun p h => .inr (.inr (inside p h)))
  have address : s.reg 8#5 + 64#64 = slot.base := by
    rw [view.context]
    change c.view.reg 2#5 - 320#64 + 64#64 = c.view.reg 2#5 - 1184#64 + 928#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have align : (s.reg 8#5 + 64#64).toNat % 8 = 0 := by
    rw [view.context]
    have a (p : Addr) : p - 320#64 + 64#64 = p - 256#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [a, BitVec.toNat_sub]
    have aligned := c.caller.stackAligned
    change (2^64 - 256 + (c.cpu.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  obtain ⟨_, native⟩ := ordinaryPadded_borrowed c
  have grant (e : Access) (hit : e ∈ dataEvents chooseShortCode s) :
      e.permitted s.mem = true ∧ RAMWindow e.span.1 e.span.2 := by
    rw [chooseShort_data, List.mem_singleton] at hit
    subst e
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨align, ?_⟩, ?_⟩
    · rw [address]
      exact native.keepsRead _ _ input
    · simpa only [Access.span, Width.bytes, address] using ram
  have split : final.take 29 ++ chooseShortImage ++ final.drop 33 = final := by decide +kernel
  have even : s.pc.toNat % 2 = 0 := by
    rw [view.pc, BitVec.add_assoc]
    exact forwardEven base 542 (by have := c.caller.imageAligned; omega) (by decide)
  exact segmentFromLoadedText (base + 464#64) (final.take 29) chooseShortImage (final.drop 33) chooseShortCode
    view.pc even (by rw [split]; exact text.loaded) (byteLength final + 2) text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun e h => (grant e h).1) (fun e h => (grant e h).2)

set_option maxRecDepth 16384 in
theorem ordinarySelected_borrowed {base : Addr} (c : Invocation base) :
    BorrowedPhase c.memory.scope.protected c.view (selected (markEntry c) c.message.bytes.size) := by
  obtain ⟨head, padded⟩ := ordinaryPadded_borrowed c
  have choice : ScopedSeedPhase c.memory.scope (padDone c) (selected (markEntry c) c.message.bytes.size) :=
    ScopedSeedPhase.segment (ordinaryChoosePadding c) chooseShort_checked.1 chooseShort_checked.2 chooseShort_bound
  obtain ⟨tail, chosen⟩ := BorrowedPhase.fromSeed choice (c.scoped.preserved padded.permissions)
  exact ⟨head ++ tail, padded.append chosen⟩

end Crypto.SHA512Blocks.RISCV64.Caller
