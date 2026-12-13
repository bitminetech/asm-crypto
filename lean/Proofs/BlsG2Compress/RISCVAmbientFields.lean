import Proofs.BlsG2Compress.RISCVAmbientPieces

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem BytesNative.retire_ambient {base : Addr} {c : Caller base} {child : Crypto.BlsFpToBytes.RISCV64.StandardCall.Invocation (Callee.toHigh.base base)}
    {entry p q r s out current serial : CPU} {a b d e f : List (List Access)}
    (run : BytesNative child entry a b d e f p q r s out) (ctx : Context (clip c) entry)
    (env : c.Environment) (tick : Nat) (seen : entry = view (scope base c.cpu) serial)
    (same : BorrowAgreement (scope base c.cpu).protected serial current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ m final physical, PolySailRun env.schedule tick machine current (Crypto.BlsFpToBytes.RISCV64.StandardCall.events a b d e f) m final ∧
      Retirement c serial out (Crypto.BlsFpToBytes.RISCV64.StandardCall.events a b d e f) machine physical final m := by
  let wrapper : Crypto.BlsFpToBytes.RISCV64.StandardCall.Image := .wrapper
  let canonical : Crypto.BlsFpToBytes.RISCV64.StandardCall.Image := .child .canonical
  let multiply : Crypto.BlsFpToBytes.RISCV64.StandardCall.Image := .child .multiply
  obtain ⟨m₁, s₁, phys₁, n₁, ret₁⟩ := leaf_actual (.toBytes wrapper) run.start ctx env tick seen same
    (bytes_valid wrapper) (bytes_certificate wrapper) board state
  have ctx₁ := ctx.advancePoly run.start
  obtain ⟨m₂, s₂, phys₂, n₂, ret₂⟩ := leaf_actual (.toBytes canonical) run.before ctx₁ env
    (tick + a.length) ret₁.clipped ret₁.related (bytes_valid canonical) (bytes_certificate canonical) (board.of_system ret₁.stable) ret₁.agrees
  have ctx₂ := ctx₁.advancePoly run.before
  obtain ⟨m₃, s₃, phys₃, n₃, ret₃⟩ := leaf_actual (.toBytes multiply) run.product ctx₂ env
    (tick + a.length + b.length) ret₂.clipped ret₂.related (bytes_valid multiply) (bytes_certificate multiply) (board.of_system (ret₁.stable.trans ret₂.stable)) ret₂.agrees
  have ctx₃ := ctx₂.advancePoly run.product
  obtain ⟨m₄, s₄, phys₄, n₄, ret₄⟩ := leaf_actual (.toBytes canonical) run.after ctx₃ env
    (tick + a.length + b.length + d.length) ret₃.clipped ret₃.related (bytes_valid canonical) (bytes_certificate canonical)
    (board.of_system (ret₁.stable.trans (ret₂.stable.trans ret₃.stable))) ret₃.agrees
  have ctx₄ := ctx₃.advancePoly run.after
  obtain ⟨m₅, s₅, phys₅, n₅, ret₅⟩ := leaf_actual (.toBytes wrapper) run.finish ctx₄ env
    (tick + a.length + b.length + d.length + e.length) ret₄.clipped ret₄.related (bytes_valid wrapper) (bytes_certificate wrapper)
    (board.of_system (ret₁.stable.trans (ret₂.stable.trans (ret₃.stable.trans ret₄.stable)))) ret₄.agrees
  have throughPair := n₁.append n₂
  have throughMul := throughPair.append (by simpa only [List.length_append, Nat.add_assoc] using n₃)
  have throughCanonical := throughMul.append (by simpa only [List.length_append, Nat.add_assoc] using n₄)
  have complete := throughCanonical.append (by simpa only [List.length_append, Nat.add_assoc] using n₅)
  have retired := ((((ret₁.append ret₂).append ret₃).append ret₄).append ret₅)
  refine ⟨m₅, s₅, phys₅, complete, ?_⟩
  simpa only [Crypto.BlsFpToBytes.RISCV64.StandardCall.events, List.append_assoc] using retired

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem sign_retire_ambient {base : Addr} {c : Caller base} {s t serial current : CPU}
    {events : List (List Access)}
    (run : Crypto.BlsFp2SignBit.RISCV64.StandardCall.LinkedRun (Callee.signBit.base base) s events t)
    (ctx : Context (clip c) s) (env : c.Environment) (tick : Nat)
    (seen : s = view (scope base c.cpu) serial)
    (same : BorrowAgreement (scope base c.cpu).protected serial current)
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine current) :
    ∃ m out physical, PolySailRun env.schedule tick machine current events m out ∧
      Retirement c serial t events machine physical out m := by
  induction run generalizing serial current machine tick with
  | done => exact ⟨machine, current, serial, .nil _ _ _, ⟨.nil _, seen, fun _ _ => rfl, state, fun _ _ => rfl, same⟩⟩
  | @segment s middle t image ops first rest checked tail ih =>
    obtain ⟨mid, actual, physical, before, front⟩ :=
      leaf_actual (.sign image) checked ctx env tick seen same image.valid image.certificate board state
    obtain ⟨last, out, final, after, back⟩ :=
      ih (ctx.advancePoly checked) (tick + first.length) front.clipped front.related (board.of_system front.stable) front.agrees
    exact ⟨last, out, final, before.append after, front.append back⟩

end Crypto.BlsG2Compress.RISCV64
