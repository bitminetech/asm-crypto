import Proofs.KzgG1Lincomb.Buffers

set_option autoImplicit false
namespace Crypto.Kzg.G1Lincomb
open Crypto.Kzg.G1Fft (Frame same_point)
open Crypto.Kzg.BatchInverse (Outside Stack scalar_same residue)
open Crypto.BlsG1Double (readPoint)
variable {r : Request} {f : Stack} {c : Cursor} {op : Site} {m t u : Arm64.Memory}

theorem Protected.push (l : Enough r f) (g : Outside f.callee m t)
    (perm : ∀ p, t.perm p = m.perm p) : Protected r f m t := by
  have split : f.callee.Disjoint f.savedArea :=
    l.good.separate _ _ _ _ (by have := l.good.fits;unfold Stack.bytes;omega)
      (by have := l.good.fits;unfold Stack.bytes;omega)
  exact .stack (fun p hp => g p (mt (l.child p) hp)) perm
    (fun p hp => g p (fun hit => split p ⟨hit,hp⟩))

theorem pass (l : Enough r f) (hc : c.Valid r.n op) (g : Outside f.callee m t) :
    (ChildInputs r f c m op → ChildInputs r f c t op) ∧
    (∀ u, ChildResult r f c t u op → ChildResult r f c m u op) := by
  unfold ChildInputs ChildResult
  by_cases e : op = .canonical
  · subst op
    have same : residue t (factor r c).base = residue m (factor r c).base :=
      scalar_same (l.scalar hc).valid rfl
        (fun p hp => g p (fun hit => (l.scalar hc).above p ⟨hp,hit⟩))
    simp only [if_true,same]
    exact ⟨id,fun _ => id⟩
  have a := l.blocks hc
  have left := same_point (t := t) (m := m) a.x.valid
    (a.x.width.trans (if_neg e)) (fun p hp => g p (fun hit => a.x.above p ⟨hp,hit⟩))
  have right := same_point (t := t) (m := m) a.y.valid
    (a.y.width.trans (if_neg e)) (fun p hp => g p (fun hit => a.y.above p ⟨hp,hit⟩))
  simp only [if_neg e,PointInput,left,right]
  exact ⟨id,fun _ => id⟩

theorem dest_live (l : Enough r f) (hc : c.Valid r.n op) :
    ∀ p, (op.dest r f c).Contains p → r.writable p := by
  intro p hp
  rw [Site.dest] at hp
  split at hp
  · rename_i e
    subst op
    exact .inl (Crypto.HMACSHA256.regionSlice_inside _ _ _ l.valid.scratch (l.converted_fit hc) p hp)
  exact l.space_live (by decide : 0 < 258) p hp

theorem kept_workspace (l : Enough r f) (hc : c.Valid r.n op)
    (h : Frame f (op.dest r f c) m t) :
    ∀ p, f.workspace.Contains p → t.cells p = m.cells p :=
  fun p hp => h p (fun hit => l.good.callee_workspace p ⟨hit,hp⟩)
    (fun hit => l.apart p (.inr (dest_live l hc p hit)) (l.good.inside _ _ l.good.workspace_fits p hp))

end Crypto.Kzg.G1Lincomb
