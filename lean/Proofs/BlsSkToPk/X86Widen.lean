import Proofs.X86_64.LinkedExecution

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay)

theorem widen {ι : Type} {f : Family ι} {a b : Authority} {s t : Cpu} {e : List Event}
    (path : LinkedReplay f a s e t)
    (read : ∀ p, a.readable p → b.readable p)
    (write : ∀ p, a.writable p → b.writable p)
    (exec : ∀ p, a.executable p → b.executable p) : LinkedReplay f b s e t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form obs rights rest ih =>
    refine .step live fetched form obs ⟨?_,?_⟩ ih
    · intro p hit
      exact ⟨(rights.1 p hit).1,exec p (rights.1 p hit).2⟩
    · intro access seen p hit
      obtain ⟨h,g⟩ := rights.2 access seen p hit
      refine ⟨h,?_⟩
      split at g <;> rename_i test <;> simp only [test,if_true,if_false]
      · exact write p g
      · exact read p g

end Crypto.BlsSkToPk.X86_64
