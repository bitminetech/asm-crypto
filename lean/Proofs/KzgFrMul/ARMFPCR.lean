import Proofs.KzgFrMul.ARMEqual
import Proofs.KzgFrNeg.ARM64FPCR

namespace Crypto.Kzg.FrMul.ARM64

open Crypto.ARM64.Imported
open Crypto.KzgFrNeg.ARM64 (FramedExecution modelStep modelEnvironment framed_schedule)

theorem referenceWithFPCR {base : BitVec 64} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedExecution (program base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ 219 ∧ Result c out := by
  obtain ⟨out, events, execution, bound, result, _⟩ := kzg_fr_mul.equal.referenceAndSafety c env
  exact ⟨out, events, framed_schedule execution fpcr, bound, result⟩

end Crypto.Kzg.FrMul.ARM64
