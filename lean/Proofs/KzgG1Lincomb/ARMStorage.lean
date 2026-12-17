import Proofs.KzgG1Lincomb.ARMSession

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

open Crypto.Kzg.BatchInverse (Scratch)
namespace Session

def SameImage (rom : Region → Prop) (s t : State) :=
  ∀ a, rom a → ∀ p, a.Contains p →
    (view t).cells p = (view s).cells p ∧ (view t).perm p = (view s).perm p

structure Storage (w : Session) where
  rom : Region → Prop
  fixed : ∀ a, rom a → Immutable w.req w.frame a
  room : 1424 ≤ w.frame.child
  aligned : w.base.toNat % 4 = 0

variable {w : Session} {b : Bool} {op : Site} {a f' : Region} {n : Nat}

theorem Active.stable (h : w.Active b s) (k : Storage w) :
    SameImage k.rom (w.entry b) s := by
  intro a ha p hp
  have fixed := k.fixed a ha
  exact ⟨h.intact.outside p (fun hs => fixed.away p ⟨hs,hp⟩) (fixed.frozen p hp),h.intact.perm p⟩

theorem Storage.safe (k : Storage w) (ha : k.rom a) (d : Dest w.req w.frame f' n) :
    f'.Disjoint a := by
  intro p hp
  have fixed := k.fixed a ha
  exact (d.writable p hp.1).elim (fixed.frozen p hp.2) (fun hs => fixed.away p ⟨hs,hp.2⟩)

theorem Storage.below (k : Storage w) (ha : k.rom a) (d : Scratch w.frame f') :
    f'.Disjoint a := fun p hp => (k.fixed a ha).away p ⟨w.layout.child p (d.inside p hp.1),hp.2⟩

theorem Incoming.operands (h : w.Incoming b op c s) : Operands w.req w.frame c op :=
  w.layout.blocks h.valid

theorem Incoming.aligned (h : w.Incoming b op c s) : (s.sp).toNat % 16 = 0 := by
  rw [h.stack]
  exact w.layout.stack

theorem Incoming.returned (h : w.Incoming b op c s) (k : Storage w) :
    (returnSite s).toNat % 4 = 0 := by
  rw [h.linkReg,link]
  have := k.aligned
  cases op <;> simp only [Crypto.Kzg.G1Lincomb.ARM64.site,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

#print axioms Active.stable
#print axioms Incoming.returned
end Session

end Crypto.Kzg.G1Lincomb.ARM64
