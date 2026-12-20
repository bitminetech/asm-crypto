import EthLib.Cryptography.Kzg.Cells

set_option autoImplicit false
namespace Crypto.Kzg.BatchImages.ArrayLengths
open EthLib.Cryptography.Kzg (KzgError fftFieldIter fftField shiftVals shiftValsAux)
open EthLib.Cryptography.Bls (Fr)

theorem fft_size (a b : Array Fr) (inv : Bool) : (fftField a b inv).size = a.size := by
  have iter (c d : Array Fr) : (fftFieldIter c d).size = c.size := by
    unfold fftFieldIter
    split
    · exact Vector.size_toArray _
    · rfl
  cases inv <;> simp only [fftField, Bool.false_eq_true, if_false, if_true, Array.size_map, iter]

theorem shift_size (a : Array Fr) (k : Fr) : (shiftVals a k).size = a.size := by
  have shift (f k : Fr) (xs : List Fr) : (shiftValsAux f k xs).length = xs.length := by
    induction xs generalizing k with
    | nil => rfl
    | cons x xs ih => simp [shiftValsAux, ih]
  simp only [shiftVals, List.size_toArray, shift, Array.length_toList]

private theorem map_length {α β : Type} {f : α → Except KzgError β}
    (xs : List α) (ys : List β) (ok : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => rw [← (show [] = ys from Except.ok.inj ok)]; rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    cases ha : f a <;> cases ht : xs.mapM f <;>
      simp only [ha, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        reduceCtorEq] at ok
    subst ys
    simp [ih _ ht]

theorem parsed_size {α β : Type} {f : α → Except KzgError β}
    (xs : Array α) (ys : Array β) (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size := by
  rw [← (show xs.toList.toArray = xs from Array.toArray_toList), List.mapM_toArray] at ok
  cases h : xs.toList.mapM f with
  | error e => rw [h] at ok; contradiction
  | ok zs =>
    rw [h] at ok
    have eq : zs.toArray = ys := Except.ok.inj ok
    rw [← eq, List.size_toArray, map_length _ _ h, Array.length_toList]

end Crypto.Kzg.BatchImages.ArrayLengths
