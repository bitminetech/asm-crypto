import Proofs.KzgBatchInverse.X86Local
import Proofs.KzgBatchInverse.X86Schedule

namespace Crypto.Kzg.BatchInverse.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

theorem Result.restore (c : Context) (t : Cpu) (m : Mem)
    (h : Result c.entry t)
    (held : ∀ p, c.req.dest.Contains p → t.mem.read p = m.read p)
    (v : c.req.Valid) : Result c.entry {t with mem := m} := by
  refine ⟨?_,h.status,h.pc,h.stack,h.live,h.saved,h.platform⟩
  refine Eq.trans ?_ h.output
  apply words_same v.output 0 c.req.count (by simp [Request.dest])
  intro i _ hi p hit
  have e := held p (v.writes (by omega) p hit)
  simp only [view,byteView,Arm64.Memory.ofFn,e]

end Crypto.Kzg.BatchInverse.X86_64
