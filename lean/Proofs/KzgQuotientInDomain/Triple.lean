import Proofs.KzgQuotientInDomain.Frozen

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (Stack Scratch)

structure Triple (r : Request) (f : Stack) (l b d : Region) : Prop where
  x : Block r f l
  y : Block r f b
  z : Output r f d
  first : d.Disjoint l
  second : d.Disjoint b

variable {r : Request} {f : Stack} {i : Nat} {op : Field} {a b d : Region}

theorem triple (h : Layout r f) (hi : i < 4096)
    (l : a = op.left r f i) (x : b = op.right r f i) (z : d = op.dest r f i) :
    Triple r f a b d := by
  obtain ⟨u,v,w,e,k⟩ := h.blocks hi op
  rw [l,x,z]
  exact ⟨u,v,w,e,k⟩

theorem Block.avoid (h : Block r f a) (k : Scratch f b) : b.Disjoint a :=
  fun p hp => h.above p ⟨hp.2,k.inside p hp.1⟩

theorem Layout.link_aligned (l : Layout r f) : (f.low - 8#64).toNat % 16 = 8 := by
  have h := l.stack
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

end Crypto.Kzg.QuotientInDomain
