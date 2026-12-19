import Proofs.KzgVerifyImpl.Stores
import Proofs.KzgVerifyImpl.Decision

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

theorem Operands.spill {l : Layout} {k : Stack} {m n : Arm64.Memory} {a : Input}
    (d : Operands l m a) (s : Space l k) (f : ∀ p, ¬k.full.Contains p → n.cells p = m.cells p) :
    AfterStart l n a := by
  have keep (b : Slot) : Unchanged m n ⟨l.ptr b,b.width⟩ := by
    rw [← l.at_slot]
    exact fun p h => f p (fun x => s.saved b p ⟨x,h⟩)
  exact ⟨⟨d.setup.preserve s.layout.key (fun p h => f p (fun x => s.key p ⟨x,h⟩)),
    d.commitment.preserve (s.layout.extent .commitment) (keep .commitment),
    d.proof.preserve (s.layout.extent .proof) (keep .proof),
    d.z.keep (s.layout.extent .z) (keep .z),d.y.keep (s.layout.extent .y) (keep .y),
    d.setupCurve,d.commitmentCurve,d.proofCurve⟩⟩

theorem Effect.unchanged {l : Layout} {k : Stack} {m n : Arm64.Memory}
    (e : Effect l k m n) {r : Region} (s : k.full.Disjoint r) (w : l.state.Disjoint r)
    (o : l.out.Disjoint r) : Unchanged m n r :=
  fun p h => e.frame p (fun x => w p ⟨x,h⟩) (fun x => o p ⟨x,h⟩) (fun x => s p ⟨x,h⟩)

theorem Effect.refl (l : Layout) (k : Stack) (m : Arm64.Memory) : Effect l k m m :=
  (Trail.refl l k m).toEffect

#print axioms Operands.spill
#print axioms Effect.unchanged
#print axioms Effect.refl

end Crypto.Kzg.VerifyImpl
