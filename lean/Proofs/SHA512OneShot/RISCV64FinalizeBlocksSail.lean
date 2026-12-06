import Proofs.SHA512OneShot.RISCV64FinalizeBlocks
import Proofs.SHA512OneShot.RISCV64FinalClearSail
import Proofs.SHA512Block.RISCV64SeedFinalSail

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath public_path)
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count borrowedSegment_observed
  observePolyCode observePolyCode_length observePoly_eq observeAppend)

private def afterPad : List Reg := [0, 2, 8, 9, 18]
private def beforeDecision := seedFinalChooseBlock.dropLast
private def extraKnown := (publicPath extraBlockCall afterPad).getD []

private theorem decisionObserved {s t : CPU} (same : PublicFlow afterPad s t) :
    observePolyCode seedFinalChooseBlock s = observePolyCode seedFinalChooseBlock t := by
  have shape : seedFinalChooseBlock = beforeDecision ++ [scalar (.branch .ltu 5 6 34#64) 4] := by decide +kernel
  have checked : (publicPath beforeDecision afterPad).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨events, state⟩ := public_path flow same
  have common := (observePoly_eq beforeDecision s).trans (events.trans (observePoly_eq beforeDecision t).symm)
  have tail (u : CPU) : observePolyCode [scalar (.branch .ltu 5 6 34#64) 4] u = [[Access.fetch u.pc 4]] := rfl
  rw [shape, observeAppend, observeAppend, common, tail, tail, state.pc]

structure PrepareLengthPlacement (s : CPU) (length : BitVec 64) where
  decidePad : SegmentAccess seedFinalChooseBlockImage seedFinalChooseBlock s (padDecision s)
  extraCall : 112 ≤ length.toNat % 128 → SegmentAccess extraBlockCallImage extraBlockCall (padDecision s) (padExtraEntry s)
  compress : 112 ≤ length.toNat % 128 → CompressorPlacement 1 (padExtraEntry s)
  startClear : 112 ≤ length.toNat % 128 → SegmentAccess clearSetupImage clearSetup
    (padExtraReturn s) (execute clearSetup (padExtraReturn s))
  clear : 112 ≤ length.toNat % 128 → ClearPlacement 14 (execute clearSetup (padExtraReturn s))

private theorem samePointers {s t : CPU} (length : BitVec 64) (same : PublicFlow afterPad s t)
    (cs : s.mem.read64 (s.reg 8#5 + 64#64) = length) (ct : t.mem.read64 (t.reg 8#5 + 64#64) = length) :
    PublicFlow afterPad (padDecision s) (padDecision t) := by
  have x := paddingDecision_effect s length cs
  have y := paddingDecision_effect t length ct
  refine ⟨x.cursor.trans ((congrArg (· + (if (length &&& 127#64) < 112#64 then 46#64 else 16#64)) same.pc).trans y.cursor.symm), ?_⟩
  intro r member
  simp only [afterPad, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((same.regs 2#5 (by decide)).trans y.stack.symm)
  · exact x.context.trans ((same.regs 8#5 (by decide)).trans y.context.symm)
  · exact x.output.trans ((same.regs 9#5 (by decide)).trans y.output.symm)
  · exact x.buffer.trans ((same.regs 18#5 (by decide)).trans y.buffer.symm)

private theorem lengthPublic {s t : CPU} (length : BitVec 64) (same : PublicFlow afterPad s t)
    (cs : s.mem.read64 (s.reg 8#5 + 64#64) = length) (ct : t.mem.read64 (t.reg 8#5 + 64#64) = length)
    (p q : Block) (u : 112 ≤ length.toNat % 128 → CompressorInput (padExtraEntry s) [p])
    (v : 112 ≤ length.toNat % 128 → CompressorInput (padExtraEntry t) [q]) :
    PublicFlow afterPad (prepFinalLength s (length.toNat % 128)) (prepFinalLength t (length.toNat % 128)) := by
  have x := prepFinalLength_effect s length cs p u
  have y := prepFinalLength_effect t length ct q v
  refine ⟨x.cursor.trans ((congrArg (· + 46#64) same.pc).trans y.cursor.symm), ?_⟩
  intro r member
  simp only [afterPad, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact x.stack.trans ((same.regs 2#5 (by decide)).trans y.stack.symm)
  · exact x.context.trans ((same.regs 8#5 (by decide)).trans y.context.symm)
  · exact x.output.trans ((same.regs 9#5 (by decide)).trans y.output.symm)
  · exact x.buffer.trans ((same.regs 18#5 (by decide)).trans y.buffer.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prepareLength_sailTracePublic {s t : CPU} {a b : BorrowScope} (length : BitVec 64) (p q : Block)
    (ps : PrepareLengthPlacement s length) (pt : PrepareLengthPlacement t length)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow afterPad s t)
    (cs : s.mem.read64 (s.reg 8#5 + 64#64) = length) (ct : t.mem.read64 (t.reg 8#5 + 64#64) = length)
    (u : 112 ≤ length.toNat % 128 → CompressorInput (padExtraEntry s) [p])
    (v : 112 ≤ length.toNat % 128 → CompressorInput (padExtraEntry t) [q]) :
    let n := length.toNat % 128
    ∃ es, BorrowedSailTrace a.protected s es (prepFinalLength s n) ∧
      BorrowedSailTrace b.protected t es (prepFinalLength t n) ∧
      PublicFlow afterPad (prepFinalLength s n) (prepFinalLength t n) ∧ es.length ≤ 16600 := by
  let n := length.toNat % 128
  have preS := borrowedSegment_observed ps.decidePad (by decide +kernel) (by decide +kernel) finalChooseBlock_decode rs
  have preT := (decisionObserved same).symm ▸ (borrowedSegment_observed pt.decidePad
    (by decide +kernel) (by decide +kernel) finalChooseBlock_decode rt)
  have route := lengthPublic length same cs ct p q u v
  have firstCost : seedFinalChooseBlock.length ≤ 64 := by decide +kernel
  by_cases short : n < 112
  · have finishS : prepFinalLength s n = padDecision s := if_pos short
    have finishT : prepFinalLength t n = padDecision t := if_pos short
    refine ⟨observePolyCode seedFinalChooseBlock s, ?_, ?_, route, ?_⟩
    · change BorrowedSailTrace a.protected s _ (prepFinalLength s n)
      rw [finishS]
      exact preS
    · change BorrowedSailTrace b.protected t _ (prepFinalLength t n)
      rw [finishT]
      exact preT
    rw [observePolyCode_length]
    omega
  · have long := Nat.le_of_not_gt short
    have routeReady := samePointers length same cs ct
    have routeFlow : publicPath extraBlockCall afterPad = some extraKnown := by decide +kernel
    obtain ⟨callEvents, callS, callT, called, linked⟩ := borrowedSegment_matchedPublic_count (ps.extraCall long) (pt.extraCall long)
      (rs.preserved preS.permissions) (rt.preserved preT.permissions)
      (by decide +kernel) (by decide +kernel) extraBlockCall_sailDecode routeFlow routeReady
    have enterS := preS.append callS
    have enterT := preT.append callT
    have keep : ∀ r : Reg, r ∈ [0, 2, 10, 11, 12] → r ∈ extraKnown := by decide +kernel
    let lp := [p]
    let lq := [q]
    let entryS := padExtraEntry s
    let entryT := padExtraEntry t
    have left := u long
    have right := v long
    have inputsS := compressorOperands entryS lp left
    have inputsT := compressorOperands entryT lq right
    obtain ⟨compressedEvents, compressedS, compressedT, count⟩ := runCompressor_sailTracePublic lp lq rfl (ps.compress long) (pt.compress long)
      (deriveLoopInputs _ _ inputsS left.fit) (deriveLoopInputs _ _ inputsT right.fit)
      (rs.preserved enterS.permissions) (rt.preserved enterT.permissions)
      ⟨called.pc, fun r member => called.regs r (keep r member)⟩
    have savedS := runCompressor_one entryS p left
    have savedT := runCompressor_one entryT q right
    have one := extraBlockCall_effect (padDecision s)
    have two := extraBlockCall_effect (padDecision t)
    have links : entryS.reg 1#5 = entryT.reg 1#5 :=
      one.link.trans ((congrArg (· + 10#64) routeReady.pc).trans two.link.symm)
    have beforeClear : PublicFlow afterPad (padExtraReturn s) (padExtraReturn t) := by
      refine ⟨savedS.returns.trans (links.trans savedT.returns.symm), ?_⟩
      intro r member
      simp only [afterPad, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
      · exact savedS.stack.trans ((called.regs 2#5 (by decide +kernel)).trans savedT.stack.symm)
      · exact (savedS.saved 1).trans ((called.regs 8#5 (by decide +kernel)).trans (savedT.saved 1).symm)
      · exact (savedS.saved 2).trans ((called.regs 9#5 (by decide +kernel)).trans (savedT.saved 2).symm)
      · exact (savedS.saved 3).trans ((called.regs 18#5 (by decide +kernel)).trans (savedT.saved 3).symm)
    have midS := enterS.append compressedS
    have midT := enterT.append compressedT
    obtain ⟨clearedEvents, clearedS, clearedT, after⟩ := clearSecondBlock_sail (ps.startClear long) (pt.startClear long)
      (ps.clear long) (pt.clear long) (rs.preserved midS.permissions) (rt.preserved midT.permissions) beforeClear
    have finishS : prepFinalLength s n = clearPrefix (execute clearSetup (padExtraReturn s)) 14 := if_neg short
    have finishT : prepFinalLength t n = clearPrefix (execute clearSetup (padExtraReturn t)) 14 := if_neg short
    refine ⟨((observePolyCode seedFinalChooseBlock s ++ callEvents) ++ compressedEvents) ++ clearedEvents, ?_, ?_, route, ?_⟩
    · change BorrowedSailTrace a.protected s _ (prepFinalLength s n)
      rw [finishS]
      exact midS.append clearedS
    · change BorrowedSailTrace b.protected t _ (prepFinalLength t n)
      rw [finishT]
      exact midT.append clearedT
    simp only [List.length_append, observePolyCode_length, linked]
    have exactCall : extraBlockCall.length = 4 := by decide +kernel
    have once : 16400 * lp.length + 64 = 16464 := rfl
    rw [once] at count
    omega

end Crypto.SHA512OneShot.RISCV64
