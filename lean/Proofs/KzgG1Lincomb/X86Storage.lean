import Proofs.KzgG1Lincomb.X86Session

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

open Crypto.Kzg.BatchInverse (Scratch)
namespace Session

def SameImage (rom : Region → Prop) (s t : Cpu) :=
  ∀ a, rom a → ∀ p, a.Contains p →
    (view t).cells p = (view s).cells p ∧ (view t).perm p = (view s).perm p

structure Storage (w : Session) where
  rom : Region → Prop
  fixed : ∀ a, rom a → Immutable w.req w.frame a
  room : 1392 ≤ w.frame.child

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

theorem Incoming.aligned (h : w.Incoming b op c s) : (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [h.stack]
  have := w.layout.stack
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem Incoming.returned (h : w.Incoming b op c s) :
    canonical (returnSite s) = true := by
  rw [h.linkReg]
  exact h.active.ready.canonicalAt (i := Crypto.Kzg.G1Lincomb.X86_64.site op + 5) (by cases op <;> decide)

#print axioms Active.stable
#print axioms Incoming.returned
end Session

end Crypto.Kzg.G1Lincomb.X86_64
