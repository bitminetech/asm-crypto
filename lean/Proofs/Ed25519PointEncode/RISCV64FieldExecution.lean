import Proofs.Ed25519PointEncode.RISCV64FreezeCaller
import Proofs.Ed25519PointEncode.RISCV64MultiplyCaller

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline

theorem runMultiply {base : Addr} {c : Invocation base} {s : CPU} (aligned : base.toNat % 8 = 0)
    (x : Bool) (tail : FieldTail c (multiplyStage x) s) (env : Crypto.Ed25519.FeMul.RISCV64.Standard.SailEnvironment (multiplyCaller aligned x tail)) :
    ∃ out events, Crypto.Ed25519.FeMul.RISCV64.Standard.sailTransfer.specification.scheduled
        (multiplyCaller aligned x tail) env events out ∧
      events.length ≤ 236 ∧ Crypto.Ed25519.FeMul.RISCV64.Standard.Result (multiplyCaller aligned x tail) out.1 := by
  have complete : Crypto.Ed25519.FeMul.RISCV64.Standard.sailTransfer.specification.Complete :=
    Crypto.Ed25519.FeMul.RISCV64.Standard.ed25519_fe_mul.equal.referenceAndSafety
  obtain ⟨out, events, run, bound, result, _⟩ := complete (multiplyCaller aligned x tail) env
  exact ⟨out, events, run, bound, result⟩

theorem runFreeze {base : Addr} {c : Invocation base} {s : CPU} (aligned : base.toNat % 8 = 0)
    (x : Bool) (tail : FieldTail c (freezeStage x) s) (env : Crypto.Ed25519.Freeze.RISCV64.Standard.ed25519_fe_freeze.SailEnvironment (freezeCaller aligned x tail)) :
    ∃ out events, Crypto.Ed25519.Freeze.RISCV64.Standard.ed25519_fe_freeze.sailTransfer.specification.scheduled
        (freezeCaller aligned x tail) env events out ∧
      events.length ≤ 56 ∧ Crypto.Ed25519.Freeze.RISCV64.Standard.Result (freezeCaller aligned x tail) out.1 := by
  have complete : Crypto.Ed25519.Freeze.RISCV64.Standard.ed25519_fe_freeze.sailTransfer.specification.Complete :=
    Crypto.Ed25519.Freeze.RISCV64.Standard.ed25519_fe_freeze.equal.referenceAndSafety
  obtain ⟨out, events, run, bound, result, _⟩ := complete (freezeCaller aligned x tail) env
  exact ⟨out, events, run, bound, result⟩

end Crypto.Ed25519.PointEncode.RISCV64
