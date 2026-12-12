import Proofs.Ed25519PublicKey.RISCV64PublicSegments
import Proofs.Ed25519Expand.RISCV64SetupSail
import Proofs.Ed25519PublicKey.RISCV64BorrowedSegments

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (callerEnter PublicFlow publicPath)

private def enterRegs : List Reg := [0, 2, 10, 11]
private def savedRegs := (publicPath (callerEnter 64) enterRegs).getD []
private def headerRegs := (publicPath expandHeader savedRegs).getD []
private def copyRegs := (publicPath expandCopy headerRegs).getD []
private def callRegs := (publicPath expandCall copyRegs).getD []

set_option maxRecDepth 8192 in
theorem reboundExpandSetup_matched {s t : CPU} {a b : BorrowScope}
    (ps : ExpandSetupPlacement s) (pt : ExpandSetupPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow enterRegs s t) :
    ∃ es, BorrowedSailTrace a.protected s es ((expandHashEntry (expandSave s))) ∧
      BorrowedSailTrace b.protected t es ((expandHashEntry (expandSave t))) ∧
      PublicFlow [0, 2, 10, 11] ((expandHashEntry (expandSave s))) ((expandHashEntry (expandSave t))) ∧ es.length ≤ 128 := by
  have saveFlow : publicPath (callerEnter 64) enterRegs = some savedRegs := by decide +kernel
  have headerFlow : publicPath expandHeader savedRegs = some headerRegs := by decide +kernel
  have copyFlow : publicPath expandCopy headerRegs = some copyRegs := by decide +kernel
  have callFlow : publicPath expandCall copyRegs = some callRegs := by decide +kernel
  obtain ⟨_, saveS, saveT, saved, c0⟩ := borrowedSegment_matchedPublic_count ps.save pt.save rs rt
    (by decide +kernel) (by decide +kernel) expandSave_decode saveFlow same
  obtain ⟨_, hdrS, hdrT, header, c1⟩ := borrowedSegment_matchedPublic_count ps.header pt.header
    (rs.preserved saveS.permissions) (rt.preserved saveT.permissions)
    (by decide +kernel) (by decide +kernel) expandHeader_decode headerFlow saved
  have beforeS := saveS.append hdrS
  have beforeT := saveT.append hdrT
  obtain ⟨_, copyS, copyT, copied, c2⟩ := borrowedSegment_matchedPublic_count ps.copy pt.copy
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions)
    (by decide +kernel) (by decide +kernel) expandCopy_decode copyFlow header
  have preS := beforeS.append copyS
  have preT := beforeT.append copyT
  obtain ⟨_, calledS, calledT, args, c3⟩ := borrowedSegment_matchedPublic_count ps.call pt.call
    (rs.preserved preS.permissions) (rt.preserved preT.permissions)
    (by decide +kernel) (by decide +kernel) expandCall_decode callFlow copied
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ callRegs := by decide +kernel
  refine ⟨_, preS.append calledS, preT.append calledT, ⟨args.pc, fun r h => args.regs r (subset r h)⟩, ?_⟩
  simp only [List.length_append, c0, c1, c2, c3]
  decide +kernel

end Crypto.Ed25519.Expand.RISCV64
