import Proofs.Ed25519PointEncode.ARM64FieldArguments
import Proofs.Ed25519FeMul.ARM64Ambient

namespace Crypto.Ed25519.PointEncode.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (ScheduledExecution Replay)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem runMultiply {base : Word} (c : Crypto.Ed25519.FeMul.ARM64.Standard.Invocation base)
    (env : c.Environment) :
    ∃ out seen, Replay (Crypto.Ed25519.FeMul.ARM64.image base) c.cpu
      Crypto.Ed25519.FeMul.ARM64.program seen (Crypto.Ed25519.FeMul.ARM64.Standard.run c.cpu) ∧
      ScheduledExecution (Crypto.Ed25519.FeMul.ARM64.image base) env 0 c.cpu seen out ∧
      seen.length ≤ 152 ∧ Crypto.Ed25519.FeMul.ARM64.Standard.Result c out ∧
      ∀ e ∈ seen, CallAccess (Crypto.Ed25519.FeMul.ARM64.mulScope base c.cpu) (observedAccessEvent e) := by
  exact Crypto.Ed25519.FeMul.ARM64.Standard.scheduledMul c env

theorem runFreeze {base : Word} (c : Crypto.Ed25519.Freeze.ARM64.Standard.Invocation base)
    (env : c.Environment) :
    ∃ out seen, Replay (Crypto.Ed25519.Freeze.ARM64.image base) c.cpu
      Crypto.Ed25519.Freeze.ARM64.program seen (Crypto.Ed25519.Freeze.ARM64.Standard.run c.cpu) ∧
      ScheduledExecution (Crypto.Ed25519.Freeze.ARM64.image base) env 0 c.cpu seen out ∧
      seen.length ≤ 31 ∧ Crypto.Ed25519.Freeze.ARM64.Standard.Result c out ∧
      (Crypto.X25519.Add.ARM64.readWords out.mem (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr c.cpu)).bytes =
        Crypto.Ed25519.Freeze.rfcFreeze (Crypto.Ed25519.Freeze.ARM64.Standard.input c.cpu).bytes ∧
      ∀ e ∈ seen, CallAccess (Crypto.Ed25519.Freeze.ARM64.Standard.freezeScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, seen, serial, run, bound, result, owned⟩ :=
    Crypto.Ed25519.Freeze.ARM64.Standard.scheduledFreeze c env
  refine ⟨out, seen, serial, run, bound, result, ?_, owned⟩
  have value : ofLE (Crypto.X25519.Add.ARM64.readWords out.mem
      (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr c.cpu)).bytes =
      ofLE (Crypto.Ed25519.Freeze.rfcFreeze (Crypto.Ed25519.Freeze.ARM64.Standard.input c.cpu).bytes) :=
    result.fieldValue.trans (Crypto.Ed25519.Freeze.rfcFreeze_value _).symm
  rw [← EthLib.Base.ByteOrder.toLE_ofLE
    (Crypto.X25519.Add.ARM64.readWords out.mem (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr c.cpu)).bytes, value]
  exact EthLib.Base.ByteOrder.toLE_ofLE _

end Crypto.Ed25519.PointEncode.ARM64
