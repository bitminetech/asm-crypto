import Proofs.SHA512OneShot.RISCV64ZeroPadSail
import Proofs.SHA512OneShot.RISCV64PadBlock

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute Op PublicFlow publicPath public_path)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count borrowedSegment_observed observePolyCode observePolyCode_length observePoly_eq observeAppend)

open Crypto.SHA512Block.RISCV64

private def finalPrefixInputs : List Reg := [0, 2, 10, 11]
private def firstPrefix := seedFinalPrefix.take 5
private def lastPrefix := seedFinalPrefix.drop 5
private def firstKnown := (publicPath firstPrefix finalPrefixInputs).getD []
private def zeroInputs : List Reg := [0, 2, 5, 8, 9, 18, 28]
private def zeroGuardKnown := (publicPath [seedPadGuard] zeroInputs).getD []

private theorem firstCount (s : CPU) (bytes : BitVec 64) (count : s.mem.read64 (s.reg 10#5 + 64#64) = bytes) :
    (execute firstPrefix s).reg 5#5 = bytes &&& 127#64 := by
  have value : s.mem.read64 (s.regs[10] + 64#64) = bytes := by simpa [CPU.reg] using count
  simp (config := {decide := true}) [firstPrefix, seedFinalPrefix, execute, scalar, Op.step, Instruction.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, CPU.reg, CPU.put, CPU.advance,
    Crypto.RISCV64.Width.load, value]

private theorem seedMarker_observed {s t : CPU} (bytes : BitVec 64) (same : PublicFlow finalPrefixInputs s t)
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = bytes) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = bytes) :
    observePolyCode seedFinalPrefix s = observePolyCode seedFinalPrefix t := by
  have shape : seedFinalPrefix = firstPrefix ++ lastPrefix := by decide +kernel
  have start : publicPath firstPrefix finalPrefixInputs = some firstKnown := by decide +kernel
  have rest : publicPath lastPrefix (5#5 :: firstKnown) = some ((publicPath lastPrefix (5#5 :: firstKnown)).getD []) := by decide +kernel
  obtain ⟨earlier, head⟩ := public_path start same
  have ready : PublicFlow (5#5 :: firstKnown) (execute firstPrefix s) (execute firstPrefix t) := by
    refine ⟨head.pc, ?_⟩
    intro r member
    rcases List.mem_cons.mp member with rfl | member
    · exact (firstCount s bytes cs).trans (firstCount t bytes ct).symm
    · exact head.regs r member
  obtain ⟨later, _⟩ := public_path rest ready
  rw [shape, observeAppend, observeAppend, observePoly_eq, observePoly_eq, earlier,
    observePoly_eq, observePoly_eq, later]

structure PaddedPlacement (s : CPU) (length : BitVec 64) where
  mark : SegmentAccess seedFinalPrefixImage seedFinalPrefix s (execute seedFinalPrefix s)
  zero : ZeroPadPlacement (127 - length.toNat % 128) (execute seedFinalPrefix s)

private theorem markerFlow {s t : CPU} (length : BitVec 64) (same : PublicFlow finalPrefixInputs s t)
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = length) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = length) :
    PublicFlow zeroInputs (execute seedFinalPrefix s) (execute seedFinalPrefix t) := by
  have ms := paddingPrefix_effect s length cs
  have mt := paddingPrefix_effect t length ct
  refine ⟨ms.cursor.trans ((congrArg (· + 34#64) same.pc).trans mt.cursor.symm), ?_⟩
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

set_option maxRecDepth 8192 in
theorem padBlock_sailTracePublic {s t : CPU} {a b : BorrowScope} (length : BitVec 64)
    (ps : PaddedPlacement s length) (pt : PaddedPlacement t length)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow finalPrefixInputs s t)
    (cs : s.mem.read64 (s.reg 10#5 + 64#64) = length) (ct : t.mem.read64 (t.reg 10#5 + 64#64) = length) :
    let n := length.toNat % 128
    ∃ es, BorrowedSailTrace a.protected s es (padBlock s n) ∧
      BorrowedSailTrace b.protected t es (padBlock t n) ∧
      PublicFlow [0, 2, 8, 9, 18] (padBlock s n) (padBlock t n) ∧ es.length ≤ 4096 := by
  let n := length.toNat % 128
  have markS := borrowedSegment_observed ps.mark (by decide +kernel) (by decide +kernel) finalPrefix_decode rs
  have markT := borrowedSegment_observed pt.mark (by decide +kernel) (by decide +kernel) finalPrefix_decode rt
  have common := seedMarker_observed length same cs ct
  obtain ⟨_, zeroS, zeroT, ready, count⟩ := zeroPadPrefix_sailTracePublic_count (127-n) ps.zero pt.zero
    (rs.preserved markS.permissions) (rt.preserved markT.permissions) (markerFlow length same cs ct)
  have prefixS := markS.append zeroS
  have prefixT := (common.symm ▸ markT).append zeroT
  have flow : publicPath [seedPadGuard] zeroInputs = some zeroGuardKnown := by decide +kernel
  obtain ⟨_, endS, endT, done, extra⟩ := borrowedSegment_matchedPublic_count
    (ps.zero.guard ⟨127-n, by omega⟩) (pt.zero.guard ⟨127-n, by omega⟩)
    (rs.preserved prefixS.permissions) (rt.preserved prefixT.permissions)
    (by decide +kernel) (by decide +kernel) padGuard_decode flow ready
  have kept : ∀ r : Reg, r ∈ [0, 2, 8, 9, 18] → r ∈ zeroGuardKnown := by decide +kernel
  refine ⟨_, prefixS.append endS, prefixT.append endT, ⟨done.pc, fun r h => done.regs r (kept r h)⟩, ?_⟩
  simp only [List.length_append, observePolyCode_length, extra, List.length_singleton]
  have short : seedFinalPrefix.length ≤ 31 := by decide +kernel
  omega

end Crypto.SHA512OneShot.RISCV64
