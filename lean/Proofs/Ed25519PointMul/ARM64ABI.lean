import Proofs.Ed25519PointMul.ARM64Result
import Proofs.Ed25519PointMul.ARM64PlatformCode

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

theorem modeledABI {base : Word} {c : Invocation base} {out : State} {events}
    (run : LinkedExecution (image base) c.cpu events out) (result : ReturnResult c.cpu out) :
    ModeledCPUABI c.cpu out := by
  have fields := abiFrame run
  refine ⟨?_, result.stack, fields.vectors, fields.fpsr, fields.tls⟩
  funext i
  fin_cases i
  · exact fields.platform
  all_goals first | exact result.saved ⟨0, by decide⟩ | exact result.saved ⟨1, by decide⟩ |
    exact result.saved ⟨2, by decide⟩ | exact result.saved ⟨3, by decide⟩ |
    exact result.saved ⟨4, by decide⟩ | exact result.saved ⟨5, by decide⟩ |
    exact result.saved ⟨6, by decide⟩ | exact result.saved ⟨7, by decide⟩ |
    exact result.saved ⟨8, by decide⟩ | exact result.saved ⟨9, by decide⟩ |
    exact result.saved ⟨10, by decide⟩ | exact result.saved ⟨11, by decide⟩

end Crypto.Ed25519.PointMul.ARM64
