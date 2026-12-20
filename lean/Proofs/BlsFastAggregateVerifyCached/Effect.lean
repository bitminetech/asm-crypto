import Proofs.BlsFastAggregateVerifyCached.Frame

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.BlsHashToG2Point (Retained)

structure Effect (l : Layout) (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  frame : ∀ p, ¬k.full.Contains p → ¬l.table.visited p → ¬l.out.Contains p → ¬l.work.Contains p →
    n.cells p = m.cells p

variable {l : Layout} {k j : Stack} {m n o : Arm64.Memory}

theorem Frame.effect (h : Frame k m n) (l : Layout) : Effect l k m n :=
  ⟨h.access,fun p hp _ _ _ => h.outside p hp⟩

theorem Effect.trans (a : Effect l k m n) (b : Effect l k n o) : Effect l k m o :=
  ⟨a.access.trans b.access,fun p i j x y => (b.frame p i j x y).trans (a.frame p i j x y)⟩

theorem Nested.core_effect (h : Nested k j) (room : k.fits)
    (e : BlsCoreVerifyPoint.Effect (l.core k) j m n) : Effect l k m n :=
  ⟨e.access,fun p hp _ out work => e.frame p work out (fun x => hp (h.inside room p x))⟩

#print axioms Frame.effect
#print axioms Effect.trans
#print axioms Nested.core_effect

end Crypto.BlsFastAggregateVerifyCached
