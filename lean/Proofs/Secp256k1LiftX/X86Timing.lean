import Proofs.Secp256k1LiftX.X86Prefix

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 460000

open Crypto.X86_64.Linked (LinkedReplay)

theorem Observed.public_trace {base : BitVec 64} {a b : Authority} {s t : Cpu} {p q}
    (left : Invocation base a s) (right : Invocation base b t) (same : SamePublic s t)
    (first : Observed base a s p) (second : Observed base b t q) : p = q := by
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

end Crypto.Secp256k1.LiftX.X86_64
