import Proofs.SHA512OneShot.RISCV64DynamicSailDecode
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

private def startRegs : List Reg := [0, 2, 8, 9, 18]
private def loopRegs := (publicPath clearSetup startRegs).getD []
private def nextRegs := (publicPath clearWord loopRegs).getD []

structure ClearPlacement (n : Nat) (s : CPU) where
  word : ∀ i : Fin n, SegmentAccess clearWordImage clearWord (clearPrefix s i.val) (clearPrefix s (i.val + 1))

set_option maxRecDepth 8192 in
private theorem clearPrefix_sail {s t : CPU} {a b : BorrowScope} (n : Nat)
    (ps : ClearPlacement n s) (pt : ClearPlacement n t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow loopRegs s t) :
    ∃ events, BorrowedSailTrace a.protected s events (clearPrefix s n) ∧
      BorrowedSailTrace b.protected t events (clearPrefix t n) ∧
      PublicFlow loopRegs (clearPrefix s n) (clearPrefix t n) ∧ events.length ≤ 4 * n := by
  have control : publicPath clearWord loopRegs = some nextRegs := by decide +kernel
  have subset : ∀ r : Reg, r ∈ loopRegs → r ∈ nextRegs := by decide +kernel
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, same, by simp⟩
  | succ n ih =>
    obtain ⟨_, prefixS, prefixT, entered, pcost⟩ := ih
      ⟨fun i => ps.word (i.castLE (by omega))⟩ ⟨fun i => pt.word (i.castLE (by omega))⟩
    obtain ⟨_, stepS, stepT, done, scost⟩ := borrowedSegment_matchedPublic_count (ps.word ⟨n, by omega⟩)
      (pt.word ⟨n, by omega⟩) (rs.preserved prefixS.permissions) (rt.preserved prefixT.permissions)
      (by decide +kernel) (by decide +kernel) clearWord_sailDecode control entered
    have costLimit : clearWord.length = 4 := by decide +kernel
    refine ⟨_, prefixS.append stepS, prefixT.append stepT, ⟨done.pc, fun r h => done.regs r (subset r h)⟩, ?_⟩
    simp only [List.length_append, scost, costLimit]
    omega

set_option maxRecDepth 8192 in
theorem clearSecondBlock_sail {s t : CPU} {a b : BorrowScope}
    (introS : SegmentAccess clearSetupImage clearSetup s (execute clearSetup s))
    (introT : SegmentAccess clearSetupImage clearSetup t (execute clearSetup t))
    (ps : ClearPlacement 14 (execute clearSetup s)) (pt : ClearPlacement 14 (execute clearSetup t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem) (same : PublicFlow startRegs s t) :
    ∃ events, BorrowedSailTrace a.protected s events (clearPrefix (execute clearSetup s) 14) ∧
      BorrowedSailTrace b.protected t events (clearPrefix (execute clearSetup t) 14) ∧ events.length ≤ 58 := by
  have setup : publicPath clearSetup startRegs = some loopRegs := by decide +kernel
  obtain ⟨_, prefixS, prefixT, common, pcost⟩ := borrowedSegment_matchedPublic_count introS introT rs rt
    (by decide +kernel) (by decide +kernel) clearSetup_sailDecode setup same
  obtain ⟨_, clearS, clearT, _, ccost⟩ := clearPrefix_sail 14 ps pt
    (rs.preserved prefixS.permissions) (rt.preserved prefixT.permissions) common
  refine ⟨_, prefixS.append clearS, prefixT.append clearT, ?_⟩
  simp only [List.length_append, pcost]
  have setupCost : clearSetup.length = 2 := by decide +kernel
  omega

end Crypto.SHA512OneShot.RISCV64
