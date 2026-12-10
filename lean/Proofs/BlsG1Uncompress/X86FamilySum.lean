import Proofs.X86_64.LinkedExecution

namespace Crypto.X86_64.Linked

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

variable {A B : Type}

def sumFamily (left : Family A) (right : Family B) : Family (A ⊕ B) where
  bytes := Sum.elim left.bytes right.bytes
  address := Sum.elim left.address right.address
  decoder := Sum.elim left.decoder right.decoder
  form := Sum.elim left.form right.form
  observes := Sum.elim left.observes right.observes
  observes_overlay part s m i := by
    cases part with
    | inl a => exact left.observes_overlay a s m i
    | inr b => exact right.observes_overlay b s m i
  memory_effect := by
    intro part i form s m data live seen reads
    cases part with
    | inl a => exact left.memory_effect (r := a) form s m data live seen reads
    | inr b => exact right.memory_effect (r := b) form s m data live seen reads
  platform := by
    intro part i form s live
    cases part with
    | inl a => exact left.platform (r := a) form s live
    | inr b => exact right.platform (r := b) form s live

theorem LinkedReplay.sumLeft {left : Family A} (right : Family B) {a : Authority}
    {s t : Cpu} {events : List Event} (path : LinkedReplay left a s events t) :
    LinkedReplay (sumFamily left right) a s events t := by
  induction path with
  | nil => exact .nil _
  | @step s t image instruction events data live fetched form seen grants tail ih =>
    exact .step (family := sumFamily left right) (r := .inl image) live fetched form seen grants ih

theorem LinkedReplay.sumRight (left : Family A) {right : Family B} {a : Authority}
    {s t : Cpu} {events : List Event} (path : LinkedReplay right a s events t) :
    LinkedReplay (sumFamily left right) a s events t := by
  induction path with
  | nil => exact .nil _
  | @step s t image instruction events data live fetched form seen grants tail ih =>
    exact .step (family := sumFamily left right) (r := .inr image) live fetched form seen grants ih


theorem LinkedReplay.weakenPermissions {I : Type} {family : Family I} {child parent : Authority}
    {s t : Cpu} {events : List Event} (path : LinkedReplay family child s events t)
    (read : ∀ p, child.readable p → parent.readable p)
    (write : ∀ p, child.writable p → parent.writable p)
    (exec : ∀ p, child.executable p → parent.executable p) :
    LinkedReplay family parent s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    refine .step live fetched form seen ⟨fun p hit => ⟨(grants.1 p hit).1, exec p (grants.1 p hit).2⟩, ?_⟩ ih
    intro access member p hit
    obtain ⟨canonical, available⟩ := grants.2 access member p hit
    refine ⟨canonical, ?_⟩
    cases kind : access.write
    · exact read p (by simpa only [kind, Bool.false_eq_true, if_false] using available)
    · exact write p (by simpa only [kind, if_true] using available)

end Crypto.X86_64.Linked
