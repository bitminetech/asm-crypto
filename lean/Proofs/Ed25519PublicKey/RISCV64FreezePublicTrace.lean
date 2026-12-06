import Proofs.Ed25519PublicKey.RISCV64FreezeCall
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Ed25519.Freeze.RISCV64 (program)

private def inputs : List Reg := [1, 10, 11]
private def outputs := (publicPath program inputs).getD []
private theorem freezeFlow : publicPath program inputs = some outputs := by decide +kernel

set_option maxRecDepth 8192 in
theorem freezeCall_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : SegmentAccess freezeImage program s (freezeReturned s))
    (pt : SegmentAccess freezeImage program t (freezeReturned t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [1, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (freezeReturned s) ∧
      BorrowedSailTrace b.protected t es (freezeReturned t) ∧
      (freezeReturned s).pc = (freezeReturned t).pc ∧ es.length = program.length := by
  obtain ⟨events, first, second, equal, count⟩ := borrowedSegment_matchedPublic_count ps pt rs rt
    (by decide +kernel) (by decide +kernel) freezeCall_decode freezeFlow same
  exact ⟨events, first, second, equal.pc, count⟩

set_option maxRecDepth 8192 in
theorem freezeCall_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : SegmentAccess freezeImage program s (freezeReturned s))
    (pt : SegmentAccess freezeImage program t (freezeReturned t))
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [1, 10, 11] s t) :
    ∃ es, BorrowedSailTrace a.protected s es (freezeReturned s) ∧
      BorrowedSailTrace b.protected t es (freezeReturned t) ∧
      (freezeReturned s).pc = (freezeReturned t).pc := by
  obtain ⟨es, hs, ht, pc, _⟩ := freezeCall_sailTracePublic_count ps pt rs rt same
  exact ⟨es, hs, ht, pc⟩

end Crypto.Ed25519.PublicKey.RISCV64
