import Proofs.SHA512Block.RISCV64SeedFinalSail
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute Op PublicFlow publicPath public_path)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count borrowedSegment_observed observePolyCode observePolyCode_length observePoly_eq observeAppend)

private def finalPrefixInputs : List Reg := [0, 2, 10, 11]
private def firstPrefix := seedFinalPrefix.take 5
private def lastPrefix := seedFinalPrefix.drop 5
private def firstKnown := (publicPath firstPrefix finalPrefixInputs).getD []
private def zeroInputs : List Reg := [0, 2, 5, 8, 9, 18, 28]
private def zeroGuardKnown := (publicPath [seedPadGuard] zeroInputs).getD []
private def afterZeroKnown := (publicPath seedPadBody zeroGuardKnown).getD []

private theorem firstCount (s : CPU) (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) :
    (execute firstPrefix s).reg 5#5 = 32#64 := by
  have value : s.mem.read64 (s.regs[10] + 64#64) = 32#64 := by simpa [CPU.reg] using count
  simp (config := {decide := true}) [firstPrefix, seedFinalPrefix, execute, scalar, Op.step, Instruction.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, CPU.reg, CPU.put, CPU.advance,
    Crypto.RISCV64.Width.load, value]

private theorem seedMarker_observed {s t : CPU} (same : PublicFlow finalPrefixInputs s t)
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = 32#64) :
    observePolyCode seedFinalPrefix s = observePolyCode seedFinalPrefix t := by
  have shape : seedFinalPrefix = firstPrefix ++ lastPrefix := by decide +kernel
  have start : publicPath firstPrefix finalPrefixInputs = some firstKnown := by decide +kernel
  have rest : publicPath lastPrefix (5#5 :: firstKnown) = some ((publicPath lastPrefix (5#5 :: firstKnown)).getD []) := by decide +kernel
  obtain ⟨earlier, head⟩ := public_path start same
  have ready : PublicFlow (5#5 :: firstKnown) (execute firstPrefix s) (execute firstPrefix t) := by
    refine ⟨head.pc, ?_⟩
    intro r member
    rcases List.mem_cons.mp member with rfl | member
    · exact (firstCount s cs).trans (firstCount t ct).symm
    · exact head.regs r member
  obtain ⟨later, _⟩ := public_path rest ready
  rw [shape, observeAppend, observeAppend, observePoly_eq, observePoly_eq, earlier,
    observePoly_eq, observePoly_eq, later]

set_option maxRecDepth 8192 in
private theorem zeroPadPrefix_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : ZeroPadPlacement s) (pt : ZeroPadPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow zeroInputs s t)
    (n : Nat) (bound : n ≤ 95) :
    ∃ es, BorrowedSailTrace a.protected s es (runSeedZeroPad s n) ∧
      BorrowedSailTrace b.protected t es (runSeedZeroPad t n) ∧ PublicFlow zeroInputs (runSeedZeroPad s n) (runSeedZeroPad t n) ∧ es.length ≤ n * 32 := by
  have guardFlow : publicPath [seedPadGuard] zeroInputs = some zeroGuardKnown := by decide +kernel
  have bodyFlow : publicPath seedPadBody zeroGuardKnown = some afterZeroKnown := by decide +kernel
  have subset : ∀ r : Reg, r ∈ zeroInputs → r ∈ afterZeroKnown := by decide +kernel
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ n ih =>
    obtain ⟨_, prevS, prevT, ready, prev⟩ := ih (by omega)
    obtain ⟨_, guardS, guardT, guarded, c0⟩ := borrowedSegment_matchedPublic_count (ps.guard ⟨n, by omega⟩) (pt.guard ⟨n, by omega⟩)
      (rs.preserved prevS.permissions) (rt.preserved prevT.permissions)
      (by decide +kernel) (by decide +kernel) padGuard_decode guardFlow ready
    have preS := prevS.append guardS
    have preT := prevT.append guardT
    obtain ⟨_, moreS, moreT, after, c1⟩ := borrowedSegment_matchedPublic_count (ps.zero ⟨n, by omega⟩) (pt.zero ⟨n, by omega⟩)
      (rs.preserved preS.permissions) (rt.preserved preT.permissions)
      (by decide +kernel) (by decide +kernel) padBody_decode bodyFlow guarded
    rw [padCycle_step s n] at moreS
    rw [padCycle_step t n] at moreT
    rw [padCycle_step s n, padCycle_step t n] at after
    refine ⟨_, preS.append moreS, preT.append moreT, ⟨after.pc, fun r h => after.regs r (subset r h)⟩, ?_⟩
    simp only [List.length_append, c0, c1]
    have step : [seedPadGuard].length + seedPadBody.length ≤ 32 := by decide +kernel
    omega

private theorem markerResult {s t : CPU} (same : PublicFlow finalPrefixInputs s t)
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = 32#64) :
    PublicFlow zeroInputs (execute seedFinalPrefix s) (execute seedFinalPrefix t) := by
  have ms := seedFinalPrefix_effect s cs
  have mt := seedFinalPrefix_effect t ct
  refine ⟨ms.pc.trans ((congrArg (· + 34#64) same.pc).trans mt.pc.symm), ?_⟩
  intro r present
  simp only [zeroInputs, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact ms.stack.trans ((same.regs 2#5 (by decide)).trans mt.stack.symm)
  · exact ms.index.trans mt.index.symm
  · exact ms.context.trans ((same.regs 10#5 (by decide)).trans mt.context.symm)
  · exact ms.output.trans ((same.regs 11#5 (by decide)).trans mt.output.symm)
  · exact ms.buffer.trans ((congrArg (· + 72#64) (same.regs 10#5 (by decide))).trans mt.buffer.symm)
  · exact ms.limit.trans mt.limit.symm

attribute [local irreducible] runSeedZeroPad

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seedPadding_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : SeedFinalPlacement s) (pt : SeedFinalPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow [0, 2, 10, 11] s t)
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = 32#64) :
    ∃ es, BorrowedSailTrace a.protected s es (seedFinalEndZero s) ∧
      BorrowedSailTrace b.protected t es (seedFinalEndZero t) ∧ PublicFlow [0, 2, 8, 9, 18] (seedFinalEndZero s) (seedFinalEndZero t) ∧ es.length ≤ 4096 := by
  have markS := borrowedSegment_observed ps.entry (by decide +kernel) (by decide +kernel) finalPrefix_decode rs
  have markT := borrowedSegment_observed pt.entry (by decide +kernel) (by decide +kernel) finalPrefix_decode rt
  have common := seedMarker_observed same cs ct
  obtain ⟨_, zeroS, zeroT, done, c0⟩ := zeroPadPrefix_sailTracePublic_count ps.zeroes pt.zeroes
    (rs.preserved markS.permissions) (rt.preserved markT.permissions) (markerResult same cs ct) 95 (by decide)
  have builtS := markS.append zeroS
  have builtT := (common.symm ▸ markT).append zeroT
  have guardFlow : publicPath [seedPadGuard] zeroInputs = some zeroGuardKnown := by decide +kernel
  obtain ⟨_, exitS, exitT, endState, c1⟩ := borrowedSegment_matchedPublic_count
    (s := runSeedZeroPad (execute seedFinalPrefix s) 95) (t := runSeedZeroPad (execute seedFinalPrefix t) 95)
    (ps.zeroes.guard ⟨95, by decide⟩) (pt.zeroes.guard ⟨95, by decide⟩)
    (rs.preserved builtS.permissions) (rt.preserved builtT.permissions)
    (by decide +kernel) (by decide +kernel) padGuard_decode guardFlow done
  have subset : ∀ r : Reg, r ∈ [0, 2, 8, 9, 18] → r ∈ zeroGuardKnown := by decide +kernel
  refine ⟨_, builtS.append exitS, builtT.append exitT, ⟨endState.pc, fun r h => endState.regs r (subset r h)⟩, ?_⟩
  simp only [List.length_append, c1, observePolyCode_length]
  have short : [seedPadGuard].length + seedFinalPrefix.length ≤ 128 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem seedPadding_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : SeedFinalPlacement s) (pt : SeedFinalPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow [0, 2, 10, 11] s t)
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = 32#64) :
    ∃ es, BorrowedSailTrace a.protected s es (seedFinalEndZero s) ∧
      BorrowedSailTrace b.protected t es (seedFinalEndZero t) ∧ PublicFlow [0, 2, 8, 9, 18] (seedFinalEndZero s) (seedFinalEndZero t) := by
  obtain ⟨es, a, b, f, _⟩ := seedPadding_sailTracePublic_count ps pt rs rt same cs ct
  exact ⟨es, a, b, f⟩

end Crypto.SHA512Block.RISCV64
