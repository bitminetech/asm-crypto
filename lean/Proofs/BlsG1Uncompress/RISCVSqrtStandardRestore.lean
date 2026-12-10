import Proofs.BlsFpSqrt.RISCVStandardPaired
import Proofs.BlsFpSqrt.RISCVStandardPowerView
import Proofs.BlsFp6Mul.RISCVPolyViewReplay

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_exec restricted_scope)
open Crypto.Keccak256 (byteLength)

private theorem widen_sqrt_code (scope : BorrowScope) {m : Memory} {p : Addr} {bytes : List (Array UInt8)}
    (code : Crypto.Keccak256.CodeLoaded (fun a => UInt8.ofBitVec ((restrictMem scope m).read8 a)) p bytes) :
    Crypto.Keccak256.CodeLoaded (fun a => UInt8.ofBitVec (m.read8 a)) p bytes := by
  intro i hi
  simpa only [restricted_read8] using code i hi

private theorem widen_sqrt_placement (scope : BorrowScope) {m : Memory} {p : Addr} {bytes : List (Array UInt8)}
    (given : ChunkCodePlacement bytes p (restrictMem scope m)) : ChunkCodePlacement bytes p m := by
  refine ⟨given.window, ?_, given.packed⟩
  have held (i : Nat) (hi : i < byteLength bytes + 2) : scope.protected (p + BitVec.ofNat 64 i) :=
    (restricted_scope scope m).exec _ ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp given.executable i hi)
  simpa only [restricted_exec held] using given.executable

/-- Restore a complete square-root child path from a scoped view to the actual caller. -/
theorem restore_standard_sqrt {scope : BorrowScope} {base : Addr} {small output : CPU} {events : List (List Access)}
    (walk : Crypto.BlsFpSqrt.RISCV64.Standard.Native base small events output) (actual : CPU)
    (same : small = view scope actual) :
    ∃ out, Crypto.BlsFpSqrt.RISCV64.Standard.Native base actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction walk generalizing actual with
  | done => exact ⟨actual, .done _, same, fun _ _ => rfl⟩
  | block i code placement part tail ih =>
    obtain ⟨mid, first, seen, frame⟩ := Crypto.BlsFp6Mul.RISCV64.poly_restore_replay part actual same
    obtain ⟨out, last, eq, remains⟩ := ih mid seen
    rw [same] at code placement
    exact ⟨out, .block i (widen_sqrt_code scope code) (widen_sqrt_placement scope placement) first last, eq,
      fun p away => (remains p away).trans (frame p away)⟩
  | power part tail ih =>
    obtain ⟨mid, first, seen, frame⟩ := Crypto.BlsFpSqrt.RISCV64.Standard.restore_power part actual same
    obtain ⟨out, last, eq, remains⟩ := ih mid seen
    exact ⟨out, .power first last, eq, fun p away => (remains p away).trans (frame p away)⟩

end Crypto.BlsG1Uncompress.RISCV64
