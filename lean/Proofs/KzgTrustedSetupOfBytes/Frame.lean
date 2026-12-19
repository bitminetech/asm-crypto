import Proofs.KzgTrustedSetupOfBytes.Layout
import Proofs.BlsMillerLoop.Stack
import Proofs.BlsMillerLoop.Keep
import Proofs.BlsHashToG2Point.Access

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.BlsHashToG2Point (Retained)

structure Space {v : Input} (l : Layout v) (k : Stack) : Prop where
  valid : Valid l
  room : k.fits
  lagrange : k.full.Disjoint l.lagrange.area
  monomial : k.full.Disjoint l.monomial.area
  second : k.full.Disjoint l.second.area
  out : k.full.Disjoint (settings l.out)

structure Frame (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  outside : ∀ p, ¬k.full.Contains p → n.cells p = m.cells p

structure Effect (out : Address) (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  outside : ∀ p, ¬k.full.Contains p → ¬(settings out).Contains p → n.cells p = m.cells p

variable {v : Input} {l : Layout v} {k : Stack} {m n t : Arm64.Memory} {out : Address}

theorem Frame.effect (h : Frame k m n) (out : Address) : Effect out k m n :=
  ⟨h.access,fun p a _ => h.outside p a⟩

theorem Effect.trans (h : Effect out k m n) (j : Effect out k n t) : Effect out k m t :=
  ⟨h.access.trans j.access,fun p a b => (j.outside p a b).trans (h.outside p a b)⟩

theorem Effect.inputs (h : Effect l.out k m n) (room : Space l k) (old : Contents l m) : Contents l n := by
  apply old.keep room.valid
  intro region separate kind p hit
  apply h.outside p _ (fun j => separate p ⟨hit,j⟩)
  intro q
  rcases kind with rfl | rfl | rfl
  · exact room.lagrange p ⟨q,hit⟩
  · exact room.monomial p ⟨q,hit⟩
  · exact room.second p ⟨q,hit⟩

#print axioms Frame.effect
#print axioms Effect.trans
#print axioms Effect.inputs

end Crypto.Kzg.TrustedSetupOfBytes
