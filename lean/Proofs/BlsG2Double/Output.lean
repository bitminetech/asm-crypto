import Proofs.BlsG2Double.Representation
import Proofs.BlsG2Double.Selection

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Crypto.BlsG2Double

open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (output selectMemory)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg.ARM64 (readWords)

def computedBase (l : Layout) : Word := l.work + 672#64

theorem chosen_point (m : Arm64.Memory) (dst source computed : Word) (zero : Bool) :
    pointValue (selectMemory m dst source computed zero 36) dst =
      pointValue m (if zero then source else computed) := by
  have component (i : Fin 6) :=
    congrArg Crypto.BlsFpNeg.Words.value (selected_component m dst source computed zero i)
  have x0 := component 0
  simp only [Fin.val_zero, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at x0
  have normalize (p : Word) (a b : BitVec 64) : p + a + b = p + (a + b) := BitVec.add_assoc p a b
  unfold pointValue readFp2 Crypto.BlsFp2Add.Coefficients.values
  simp only [normalize, show 96#64 + 48#64 = 144#64 from rfl, show 192#64 + 48#64 = 240#64 from rfl]
  exact Prod.ext (Prod.ext x0 (component 1)) (Prod.ext (Prod.ext (component 2) (component 3))
    (Prod.ext (component 4) (component 5)))

theorem computed_point {l : Layout} {m : Arm64.Memory} {input : Fin 3 → Pair} {work : Fin 10 → Option Pair}
    {expected : Coordinates} (view : View l m input work) (calculated : output work = some expected) :
    pointValue m (computedBase l) = expected := by
  unfold output at calculated
  cases x : work 7 <;> cases y : work 8 <;> cases z : work 9 <;> simp only [x, y, z, reduceCtorEq] at calculated
  rename_i X Y Z
  have same : (X,Y,Z) = expected := Option.some.inj calculated
  rw [← same]
  have hX := view.initialized _ _ x
  have hY := view.initialized _ _ y
  have hZ := view.initialized _ _ z
  unfold pointValue computedBase
  change (readFp2 m (l.work + 672#64)).values = X at hX
  change (readFp2 m (l.work + 768#64)).values = Y at hY
  change (readFp2 m (l.work + 864#64)).values = Z at hZ
  simpa only [BitVec.add_assoc, show 672#64 + 96#64 = 768#64 from rfl, show 672#64 + 192#64 = 864#64 from rfl,
    hX,hY,hZ]

theorem original_point {l : Layout} {m original : Arm64.Memory} {work : Fin 10 → Option Pair}
    (view : View l m (inputValue l original) work) : pointValue m l.source = pointValue original l.source := by
  have a := view.source 0
  have b := view.source 1
  have c := view.source 2
  change (readFp2 m (l.source + 0#64)).values = (readFp2 original (l.source + 0#64)).values at a
  rw [BitVec.add_zero] at a
  exact Prod.ext a (Prod.ext b c)

def zeroPair (a : Pair) : Bool := (a.1 == 0) && (a.2 == 0)

theorem output_value {l : Layout} {m start : Arm64.Memory} {work : Fin 10 → Option Pair}
    (canonical : ∀ i, reduced (inputValue l start i))
    (visible : View l m (inputValue l start) work)
    (calculated : output work = some (coordinates (arithmetic (decode (readPoint start l.source))))) :
    let zero := zeroPair (inputValue l m 2)
    pointValue (selectMemory m l.destination l.source (computedBase l) zero 36) l.destination =
      reference (readPoint start l.source) := by
  let p := readPoint start l.source
  have z : inputValue l start 2 = representative p.z := (bytes_value _).symm
  have flag := congrArg zeroPair ((visible.source 2).trans z)
  dsimp only
  rw [chosen_point, flag]
  have answer := reference_select p (input_canonical l start canonical)
  change reference p = if zeroPair (representative p.z) then _ else _ at answer
  cases bit : zeroPair (representative p.z)
  · simp only [bit, Bool.false_eq_true, if_false] at answer ⊢
    exact (computed_point visible calculated).trans answer.symm
  · simp only [bit, if_true] at answer ⊢
    exact (original_point visible).trans ((point_value start l.source).trans answer.symm)

end Crypto.BlsG2Double
