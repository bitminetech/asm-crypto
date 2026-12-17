import Proofs.KzgG1Fft.Protect
set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open Crypto.Kzg.BatchInverse (Stack Outside scalar_same)
open Crypto.Baseline (Region)
variable {r : Request} {f : Stack} {c : Cursor} {m t : Arm64.Memory} {op : Site} {v : Sample}

theorem Inputs.pass (h : Inputs r f c m v op) (l : Layout r f) (hc : c.Valid r.k)
    (frame : Outside f.callee m t) : Inputs r f c t v op := by
  have same (a : Region) (z : Block r f a 144) (x : Point) (p : HasPoint m a x) :
      HasPoint t a x :=
    p.move (same_point z.valid z.width (fun b hb => frame b (fun h => z.above b ⟨hb,h⟩)))
  have scalar (a : Region) (z : Block r f a 32) := scalar_same z.valid z.width
    (fun b hb => frame b (fun h => z.above b ⟨hb,h⟩))
  have x := (l.data hc.lo).toBlock
  have y := (l.data hc.hi).toBlock
  cases op <;> simp only [Inputs] at h ⊢
  · exact (scalar _ (l.root hc)).trans h
  · exact ⟨same _ y _ h.1,(scalar _ l.key.toBlock).trans h.2⟩
  · exact same _ l.temp.toBlock _ h
  · exact ⟨same _ x _ h.1,same _ l.work.toBlock _ h.2⟩
  · exact ⟨same _ x _ h.1,same _ l.temp.toBlock _ h.2⟩

theorem Protected.push (l : Layout r f) (out : Outside f.callee m t)
    (perm : ∀ p, t.perm p = m.perm p) : Protected r f m t := by
  have sep : f.callee.Disjoint f.savedArea :=
    l.good.separate _ _ _ _ (by have := l.fits;unfold Stack.bytes;omega)
      (by have := l.fits;unfold Stack.bytes;omega)
  exact .stack (out.widen l.child) perm (fun p hp => out p (fun h => sep p ⟨h,hp⟩))

#print axioms Inputs.pass
end Crypto.Kzg.G1Fft
