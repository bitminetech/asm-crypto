import Proofs.Poly1305.X86AeadLinked
import Proofs.Poly1305.X86MacEqual

namespace Crypto.Poly1305.X86_64

open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (blockPlatform savedVector)

theorem AeadReplay.context {mode base authority s t events} (run : AeadReplay mode base authority s events t) :
    blockPlatform t = blockPlatform s ∧ ∀ r, savedVector r = true → t.getXmm r = s.getXmm r := by
  induction run with
  | poly path =>
    have same := path.platform
    have fields := congrArg (fun p : _ =>
      (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1.hi)) same
    have vector := congrArg (·.2.2.1) same
    exact ⟨fields, fun r _ => congrArg (fun x : Xmms => x.get r) vector⟩
  | block path _ => exact path.context
  | cipher path _ => exact path.context
  | append _ _ a b => exact ⟨b.1.trans a.1, fun r h => (b.2 r h).trans (a.2 r h)⟩

end Crypto.Poly1305.X86_64
