import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
namespace Crypto.Kzg.Fk20
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (wordAt pointSlot word_valid word_aligned)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open EthLib.Cryptography.Kzg (TrustedSetup)

structure Pool (r : Request) (f : Stack) (p : Address) : Prop where
  valid : (Region.mk p 48).Valid
  aligned : p.toNat % 8 = 0
  stack : (Region.mk p 48).Disjoint f.area
  writable : ∀ q, (Region.mk p 48).Contains q → ¬r.writable q

variable {r : Request} {f : Stack} {p q : Address} {e : Nat} {m n k : Arm64.Memory} {st : TrustedSetup}

theorem Pool.keep (h : Pool r f p) (x : One m p) (a : Unchanged r f m n) : One n p :=
  x.keep h.valid (fun q hq => a q (fun b => h.stack q ⟨hq,b⟩) (h.writable q hq))

theorem Layout.point_write (l : Layout r f) (he : e < 128) (q : Address)
    (inside : (pointSlot r.points e).Contains q) : r.writable q :=
  .inl (l.valid.points_inside q (l.valid.point_inside he q inside))

def Pool.pad (h : Pool r f p) (l : Layout r f) (he : e < 128) (x : One m p) : Pad :=
  ⟨m,p,(pointSlot r.points e).base,h.valid,l.valid.point he,
    fun q a => h.writable q a.1 (l.point_write he q a.2),x⟩

theorem Pool.rights (h : Pool r f p) (l : Layout r f) (he : e < 128) (x : One m p)
    (read : ∀ q, (Region.mk p 48).Contains q → m.canRead q 1 = true)
    (write : ∀ q, r.writable q → m.canWrite q 1 = true) :
    (h.pad l he x).Rights := by
  constructor
  · intro j hj
    exact caller_region_read _ _ h.valid read (8*j) 8 (by change 8*j+8 ≤ 48;omega)
  · intro j hj
    exact caller_region_write _ _ (l.valid.point he) (fun q hq => write q (l.point_write he q hq))
      (8*j) 8 (by change 8*j+8 ≤ 144;omega)

theorem Pool.result (h : Pool r f p) (l : Layout r f) (he : e < 128) (x : One m p)
    (eq : n = (h.pad l he x).after 18) :
    Preserved r f m n ∧ One n p ∧
    (∀ q, n.perm q = m.perm q) ∧
    (∀ a d, m.canRead a d = true → n.canRead a d = true) ∧
    (63 ≤ e → Building r st k m e → Building r st k n (e+1)) := by
  subst n
  have frame := (pad_frame l he m).keep l (l.point_write he)
  exact ⟨frame,h.keep x frame.frame,(h.pad l he x).perm 18,
    fun a d => Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _,fun lo b => b.pad l lo he⟩

#print axioms Pool.result
end Crypto.Kzg.Fk20
