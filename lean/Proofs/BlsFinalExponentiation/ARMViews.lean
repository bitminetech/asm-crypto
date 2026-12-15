import Proofs.BlsFinalExponentiation.ARMProducts
import Proofs.BlsFinalExponentiation.ARMConjugate
import Proofs.BlsFinalExponentiation.ARMAutomorphisms
import Proofs.BlsFp12Frobenius.ARMAmbient
import Proofs.BlsFp12CyclotomicPow.ARMAmbient

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul.ARM64 (view view_mem readFp6_view restore_linked_path)
open Crypto.BlsFp12Mul (element values)
open Arm64 (State)

theorem AtCall.viewed {base : Word} {l : Layout} {st : Stage} {s : State}
    (h : AtCall base l st s) (sc : BorrowScope) : AtCall base l st (view sc s) :=
  ⟨⟨h.pc,h.link,h.live,⟨h.pointers.dst,h.pointers.src,h.pointers.work,h.pointers.table⟩,
    h.first,h.middle,h.last⟩,h.depth,h.valid⟩

theorem expected_view (site : Site) (l : Layout) (sc : BorrowScope) (s : State) :
    site.expected l (view sc s).mem = site.expected l s.mem := by
  simp only [Site.expected, element, view_mem, readFp6_view]

private theorem view_owned (s : State) {sc : BorrowScope} (p : Address) (own : sc.exclusive p) :
    (view sc s).mem.cells p = s.mem.cells p := by
  classical
  have held : sc.protected p := .inr own
  simp only [view_mem, BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    if_pos held, decide_eq_true own, Bool.and_true]
  cases s.mem.cells p with
  | none => rfl
  | some pair =>
    rcases pair with ⟨flags,byte⟩
    cases flags <;> rfl

theorem Returned.unview {l : Layout} {site : Site} {s t : State} {sc : BorrowScope}
    (outside : ∀ p, ¬sc.exclusive p → t.mem.cells p = s.mem.cells p)
    (h : Returned l site (view sc s) (view sc t)) : Returned l site s t := by
  refine ⟨h.pc,h.stack,h.live,h.status,
    ⟨h.pointers.dst,h.pointers.src,h.pointers.work,h.pointers.table⟩,
    ⟨h.platform.register,h.platform.vectors,h.platform.fpsr,h.platform.thread⟩,?_,?_⟩
  · simpa only [expected_view, values, view_mem, readFp6_view, Site.expected, element] using h.effect.written
  · intro p x y
    by_cases own : sc.exclusive p
    · simpa only [view_owned _ _ own] using h.effect.outside p x y
    · exact outside p own

theorem Paired.unview {base : Word} {l : Layout} {site : Site} {s t : State}
    {a b : BorrowScope} (h : Paired base l site (view a s) (view b t)) :
    Paired base l site s t := by
  obtain ⟨u,v,events,count,left,right,hx,hy⟩ := h
  obtain ⟨x,p,rfl,fx⟩ := restore_linked_path (scope := a) left s rfl
  obtain ⟨y,q,rfl,fy⟩ := restore_linked_path (scope := b) right t rfl
  exact ⟨x,y,events,count,p,q,hx.unview fx,hy.unview fy⟩

end Crypto.BlsFinalExponentiation.ARM64
