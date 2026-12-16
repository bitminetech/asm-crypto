import Proofs.KzgFft.X86Local


namespace Crypto.Kzg.Fft.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

theorem Result.restore (c : Context) (t : Cpu) (m : Mem)
    (h : Result c t)
    (held : ∀ p, c.req.state.Contains p → t.mem.read p = m.read p)
    (v : c.req.Valid) : Result c {t with mem := m} := by
  refine ⟨?_,h.status,h.pc,h.stack,h.live,h.saved⟩
  refine Eq.trans ?_ h.output
  apply Crypto.Kzg.BatchInverse.words_same v.state 0 c.req.n (by simp [Request.state])
  intro i _ hi p hit
  have e := held p (v.dataSlot (by omega) p hit)
  simp only [view,byteView,Arm64.Memory.ofFn,e]

end Crypto.Kzg.Fft.X86_64
