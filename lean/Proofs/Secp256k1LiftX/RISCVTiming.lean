import Proofs.Secp256k1LiftX.RISCVPrefix

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 460000

open Crypto.RISCV64.Linked (Replay)

theorem Observed.public_trace {base : BitVec 64} {s t : CPU} {p q}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t)
    (first : Observed base s p) (second : Observed base t q) : p = q := by
  have start := start_public left right same
  have tag : accepted (keyTag s) ↔ accepted (keyTag t) := by rw [same.tag]
  have small : keyX s < prime ↔ keyX t < prime := by rw [same.x]
  cases first with
  | badTag bad =>
    cases second with
    | badTag _ => exact start
    | badX ok _ | checked ok _ _ => exact (bad (tag.mpr ok)).elim
  | badX ok large =>
    cases second with
    | badTag bad => exact (bad (tag.mp ok)).elim
    | badX ok' _ => exact congrArg₂ List.append start (range_public left right same ok ok')
    | checked _ h _ => exact (large (small.mpr h)).elim
  | checked ok h obs =>
    cases second with
    | badTag bad => exact (bad (tag.mp ok)).elim
    | badX _ large => exact (large (small.mp h)).elim
    | checked ok' h' rest =>
      rw [same.actions_eq] at obs
      have eq := Recorded.public_trace left right same.work_eq obs rest
      rw [start,range_public left right same ok ok',stage_public left right same ok ok',eq]

end Crypto.Secp256k1.LiftX.RISCV64
