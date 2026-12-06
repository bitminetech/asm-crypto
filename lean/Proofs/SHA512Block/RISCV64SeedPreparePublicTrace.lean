import Proofs.SHA512Block.RISCV64SeedLengthPublicTrace

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute publicPath public_path PublicFlow)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count borrowedSegment_observed observePolyCode observePolyCode_length observePoly_eq observeAppend)

private def choosePrefix := seedFinalChooseBlock.dropLast
private def afterPaddingRegs : List Reg := [0, 2, 8, 9, 18]

private theorem choose_observed {s t : CPU} (same : PublicFlow afterPaddingRegs s t) :
    observePolyCode seedFinalChooseBlock s = observePolyCode seedFinalChooseBlock t := by
  have shape : seedFinalChooseBlock = choosePrefix ++ [scalar (.branch .ltu 5 6 34#64) 4] := by decide +kernel
  have checked : (publicPath choosePrefix afterPaddingRegs).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨events, state⟩ := public_path flow same
  have common := (observePoly_eq choosePrefix s).trans (events.trans (observePoly_eq choosePrefix t).symm)
  have tail (u : CPU) : observePolyCode [scalar (.branch .ltu 5 6 34#64) 4] u = [[Access.fetch u.pc 4]] := rfl
  rw [shape, observeAppend, observeAppend, common, tail, tail, state.pc]

private def setupOutputs := (publicPath lengthSetupCore afterPaddingRegs).getD []

set_option maxRecDepth 8192 in
private theorem chooseLengthTrace_count {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedFinalPlacement s) (pt : SeedFinalPlacement t)
    (rs : ScopedPermissions a (seedFinalEndZero s).mem) (rt : ScopedPermissions b (seedFinalEndZero t).mem)
    (same : PublicFlow afterPaddingRegs (seedFinalEndZero s) (seedFinalEndZero t))
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = 32#64)
    (bs : SeedPrefixAvailable s seedS) (bt : SeedPrefixAvailable t seedT) :
    ∃ es, BorrowedSailTrace a.protected (seedFinalEndZero s) es (seedFinalLengthStart s) ∧
      BorrowedSailTrace b.protected (seedFinalEndZero t) es (seedFinalLengthStart t) ∧
      PublicFlow [0, 2, 7, 8, 9, 18, 28] (seedFinalLengthStart s) (seedFinalLengthStart t) ∧ es.length ≤ 128 := by
  have as_ := (finalChooseView s seedS cs (zeroPad_exact s seedS cs bs)).1
  have at_ := (finalChooseView t seedT ct (zeroPad_exact t seedT ct bt)).1
  have sized : PublicFlow afterPaddingRegs (seedFinalChooseLength s) (seedFinalChooseLength t) := by
    refine ⟨as_.1.trans ((congrArg (· + 46#64) same.pc).trans at_.1.symm), ?_⟩
    intro r present
    simp only [afterPaddingRegs, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact as_.2.2.2.2.2.trans ((same.regs 2#5 (by decide)).trans at_.2.2.2.2.2.symm)
    · exact as_.2.2.1.trans ((same.regs 8#5 (by decide)).trans at_.2.2.1.symm)
    · exact as_.2.2.2.1.trans ((same.regs 9#5 (by decide)).trans at_.2.2.2.1.symm)
    · exact as_.2.2.2.2.1.trans ((same.regs 18#5 (by decide)).trans at_.2.2.2.2.1.symm)
  have chooseS := borrowedSegment_observed ps.short (by decide +kernel) (by decide +kernel) finalChooseBlock_decode rs
  have chooseT := borrowedSegment_observed pt.short (by decide +kernel) (by decide +kernel) finalChooseBlock_decode rt
  have matching := choose_observed same
  have setupFlow : publicPath lengthSetupCore afterPaddingRegs = some setupOutputs := by decide +kernel
  obtain ⟨_, setupS, setupT, known, c0⟩ := borrowedSegment_matchedPublic_count ps.length pt.length
    (rs.preserved chooseS.permissions) (rt.preserved chooseT.permissions)
    (by decide +kernel) (by decide +kernel) lengthSetup_decode setupFlow sized
  rw [lengthSetupCore_effect] at setupS setupT
  rw [lengthSetupCore_effect (seedFinalChooseLength s), lengthSetupCore_effect (seedFinalChooseLength t)] at known
  have subset : ∀ r : Reg, r ∈ [0, 2, 7, 8, 9, 18, 28] → r ∈ setupOutputs := by decide +kernel
  refine ⟨_, chooseS.append setupS, (matching.symm ▸ chooseT).append setupT,
    ⟨known.pc, fun r h => known.regs r (subset r h)⟩, ?_⟩
  simp only [List.length_append, observePolyCode_length, c0]
  decide +kernel

private def storesInputs : List Reg := [0, 2, 7, 8, 9, 18, 28]
private def reverseOutputs := (publicPath lengthReverseSetup storesInputs).getD []

set_option maxRecDepth 8192 in
theorem seedFinalPrepare_sailTracePublic_count {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedFinalPlacement s) (pt : SeedFinalPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = 32#64)
    (bs : SeedPrefixAvailable s seedS) (bt : SeedPrefixAvailable t seedT) :
    ∃ es, BorrowedSailTrace a.protected s es (seedFinalPrepared s) ∧
      BorrowedSailTrace b.protected t es (seedFinalPrepared t) ∧
      PublicFlow [0, 2, 8, 9, 18] (seedFinalPrepared s) (seedFinalPrepared t) ∧ es.length ≤ 8192 := by
  obtain ⟨_, padS, padT, padded, c0⟩ := seedPadding_sailTracePublic_count ps pt rs rt same cs ct
  obtain ⟨_, lenS, lenT, sized, c1⟩ := chooseLengthTrace_count ps pt
    (rs.preserved padS.permissions) (rt.preserved padT.permissions) padded cs ct bs bt
  have throughS := padS.append lenS
  have throughT := padT.append lenT
  obtain ⟨_, storeS, storeT, stored, c2⟩ := seedLengthStores_sailTracePublic_count ps.octets pt.octets
    (rs.preserved throughS.permissions) (rt.preserved throughT.permissions) sized 8 (by decide)
  have beforeReverseS := throughS.append storeS
  have beforeReverseT := throughT.append storeT
  have flow : publicPath lengthReverseSetup storesInputs = some reverseOutputs := by decide +kernel
  obtain ⟨_, readyS, readyT, reading, c3⟩ := borrowedSegment_matchedPublic_count ps.reverseSetup pt.reverseSetup
    (rs.preserved beforeReverseS.permissions) (rt.preserved beforeReverseT.permissions)
    (by decide +kernel) (by decide +kernel) lengthReverseSetup_decode flow stored
  have upS := beforeReverseS.append readyS
  have upT := beforeReverseT.append readyT
  have subset : ∀ r : Reg, r ∈ [0, 7, 28] → r ∈ reverseOutputs := by decide +kernel
  obtain ⟨_, reverseS, reverseT, _, c4⟩ := seedLengthReverse_sailTracePublic_count ps.reverse pt.reverse
    (rs.preserved upS.permissions) (rt.preserved upT.permissions)
    ⟨reading.pc, fun r h => reading.regs r (subset r h)⟩ 4 (by decide)
  have prepS := seedFinalPrepared_effect s seedS cs bs
  have prepT := seedFinalPrepared_effect t seedT ct bt
  refine ⟨_, upS.append reverseS, upT.append reverseT,
    ⟨prepS.pc.trans ((congrArg (· + 194#64) same.pc).trans prepT.pc.symm), ?_⟩, ?_⟩
  rotate_left
  · simp only [List.length_append, c3]
    have short : lengthReverseSetup.length ≤ 128 := by decide +kernel
    omega
  intro r present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact prepS.stack.trans ((same.regs 2#5 (by decide)).trans prepT.stack.symm)
  · exact prepS.context.trans ((same.regs 10#5 (by decide)).trans prepT.context.symm)
  · exact prepS.output.trans ((same.regs 11#5 (by decide)).trans prepT.output.symm)
  · exact prepS.buffer.trans ((congrArg (· + 72#64) (same.regs 10#5 (by decide))).trans prepT.buffer.symm)

set_option maxRecDepth 8192 in
theorem seedFinalPrepare_sailTracePublic {s t : CPU} {seedS seedT : Vector UInt8 32} {a b : BorrowScope}
    (ps : SeedFinalPlacement s) (pt : SeedFinalPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = 32#64)
    (bs : SeedPrefixAvailable s seedS) (bt : SeedPrefixAvailable t seedT) :
    ∃ es, BorrowedSailTrace a.protected s es (seedFinalPrepared s) ∧
      BorrowedSailTrace b.protected t es (seedFinalPrepared t) ∧
      PublicFlow [0, 2, 8, 9, 18] (seedFinalPrepared s) (seedFinalPrepared t) := by
  obtain ⟨es, a, b, f, _⟩ := seedFinalPrepare_sailTracePublic_count ps pt rs rt same cs ct bs bt
  exact ⟨es, a, b, f⟩

end Crypto.SHA512Block.RISCV64
