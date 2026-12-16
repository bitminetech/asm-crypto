import Proofs.KzgQuotientInDomain.Iterations
import Proofs.KzgBatchInverse.Unchanged

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Outside FieldCall Stored)
open EthLib.Cryptography.Bls (Fr)

def Unchanged (r : Request) (f : Stack) (m n : Arm64.Memory) : Prop :=
  ∀ p, ¬f.area.Contains p → ¬r.writable p → n.cells p = m.cells p

structure Preserved (r : Request) (f : Stack) (m n : Arm64.Memory) : Prop where
  frame : Unchanged r f m n
  saved : ∀ p, f.savedArea.Contains p → n.cells p = m.cells p

variable {m n u : Arm64.Memory} {f : Stack} {r : Request} {i : Nat} {k : Field}
  {a : Region} {v : Fr}

theorem Preserved.trans (h : Preserved r f m n) (g : Preserved r f n u) : Preserved r f m u :=
  ⟨fun p x y => (g.frame p x y).trans (h.frame p x y),
    fun p x => (g.saved p x).trans (h.saved p x)⟩

theorem Preserved.same (e : n = m) : Preserved r f m n := by
  subst n
  exact ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Preserved.stack (chg : Outside a m n) (inside : ∀ p, a.Contains p → f.area.Contains p)
    (away : a.Disjoint f.savedArea) : Preserved r f m n :=
  ⟨fun p hx _ => chg p (mt (inside p) hx),fun p hx => chg p (fun hp => away p ⟨hp,hx⟩)⟩

theorem Preserved.external (l : Layout r f)
    (chg : ∀ p, ¬f.callee.Contains p → ¬a.Contains p → n.cells p = m.cells p)
    (sub : ∀ p, a.Contains p → r.writable p) : Preserved r f m n := by
  have disj : f.callee.Disjoint f.savedArea := by
    have := l.good.fits
    exact l.good.separate 0 f.child (f.bytes - f.saved) f.saved
      (by unfold Stack.bytes; omega) (by unfold Stack.bytes; omega)
  exact ⟨fun p hf hw => chg p (mt (l.child p) hf) (mt (sub p) hw),
    fun p hp => chg p (fun hit => disj p ⟨hit,hp⟩)
      (fun hit => l.apart p (.inr (sub p hit)) (l.saved p hp))⟩

theorem Preserved.result (l : Layout r f) (same : Outside r.dest m n) : Preserved r f m n :=
  .external (a := r.dest) l (fun p _ => same p) (fun _ h => .inr h)

theorem Preserved.field (l : Layout r f) (hi : i < 4096) (op : Field)
    (call : FieldCall f (op.dest r f i) m n v) : Preserved r f m n := by
  have o := (l.blocks hi op).z
  have disj : f.callee.Disjoint f.savedArea := by
    have := l.good.fits
    exact l.good.separate 0 f.child (f.bytes - f.saved) f.saved
      (by unfold Stack.bytes; omega) (by unfold Stack.bytes; omega)
  exact ⟨fun p hf hw => call.unchanged p (mt (l.child p) hf)
      (fun hit => (o.writable p hit).elim hw hf),
    fun p hp => call.unchanged p (fun hit => disj p ⟨hit,hp⟩)
      (fun hit => o.saved p ⟨hit,hp⟩)⟩

end Crypto.Kzg.QuotientInDomain
