import Proofs.Ed25519PointEncode.X86FreezeCaller
import Proofs.Ed25519PointEncode.X86MultiplyCaller

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (ScheduledExecution)

theorem runMultiply {base : Val} {c : Invocation base} {s : Cpu} (aligned : PowerAlignment c)
    (x : Bool) (tail : FieldTail c (multiplyStage x) s) (env : (multiplyCaller aligned x tail).Environment) :
    ∃ out events,
      ScheduledExecution Crypto.Ed25519.FeMul.X86_64.instructions (multiplyBase base)
        c.auth env 0 ((multiplyStage x).called s) events out ∧
      events.length ≤ 157 ∧ Crypto.Ed25519.FeMul.X86_64.Standard.Result (multiplyCaller aligned x tail) out := by
  have complete : Crypto.Ed25519.FeMul.X86_64.Standard.specification.Complete :=
    Crypto.Ed25519.FeMul.X86_64.Standard.ed25519_fe_mul.equal.referenceAndSafety
  obtain ⟨out, events, run, bound, result, _⟩ := complete (multiplyCaller aligned x tail) env
  exact ⟨out, events, run, bound, result⟩

theorem runFreeze {base : Val} {c : Invocation base} {s : Cpu} (aligned : PowerAlignment c)
    (x : Bool) (tail : FieldTail c (freezeStage x) s) (env : (freezeCaller aligned x tail).Environment) :
    ∃ out events,
      Crypto.Ed25519.Freeze.X86_64.ScheduledExecution Crypto.Ed25519.Freeze.x86Instructions (freezeBase base)
        c.auth env 0 ((freezeStage x).called s) events out ∧
      events.length ≤ 39 ∧ Crypto.Ed25519.Freeze.X86_64.Standard.Result (freezeCaller aligned x tail) out := by
  have complete : Crypto.Ed25519.Freeze.X86_64.Standard.specification.Complete :=
    Crypto.Ed25519.Freeze.X86_64.Standard.ed25519_fe_freeze.equal.referenceAndSafety
  obtain ⟨out, events, run, bound, result, _⟩ := complete (freezeCaller aligned x tail) env
  exact ⟨out, events, run, bound, result⟩

end Crypto.Ed25519.PointEncode.X86_64
