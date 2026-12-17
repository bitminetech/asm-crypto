import Proofs.KzgG1Lincomb.RISCVSession

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

open Crypto.Kzg.BatchInverse (Scratch)
namespace Session

def SameImage (rom : Region → Prop) (s t : CPU) :=
  ∀ a, rom a → ∀ p, a.Contains p →
    (view t).cells p = (view s).cells p ∧ (view t).perm p = (view s).perm p

structure Storage (w : Session) where
  rom : Region → Prop
  fixed : ∀ a, rom a → Immutable w.req w.frame a
  room : 1504 ≤ w.frame.child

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

theorem Incoming.aligned (h : w.Incoming b op c s) : (s.reg 2#5).toNat % 16 = 0 := by
  rw [h.stack]
  exact w.layout.stack

theorem Incoming.returned (h : w.Incoming b op c s) :
    (returnSite s).toNat % 2 = 0 := by
  rw [h.linkReg,link]
  have := h.active.ready.exec.align
  cases op <;> simp only [Crypto.Kzg.G1Lincomb.RISCV64.site,BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

#print axioms Active.stable
#print axioms Incoming.returned
end Session

end Crypto.Kzg.G1Lincomb.RISCV64
