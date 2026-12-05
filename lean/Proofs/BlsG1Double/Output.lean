import Proofs.BlsG1Double.Representation
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Crypto.BlsG1Double

open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice)

def computedBase (l : Layout) : Word := l.work + 336#64

theorem chosen_point (m : Arm64.Memory) (dst source computed : Word) (zero : Bool) :
    pointValue (selectMemory m dst source computed zero 18) dst =
      pointValue m (if zero then source else computed) := by
  have x := congrArg Crypto.BlsFpNeg.Words.value (selected_coordinate m dst source computed zero 0)
  have y := congrArg Crypto.BlsFpNeg.Words.value (selected_coordinate m dst source computed zero 1)
  have z := congrArg Crypto.BlsFpNeg.Words.value (selected_coordinate m dst source computed zero 2)
  generalize mem : selectMemory m dst source computed zero 18 = out
  rw [mem] at x y z
  have low : fieldValue out dst = fieldValue m (if zero then source else computed) := by
    change (readWords out (dst + 0#64)).value = (readWords m ((if zero then source else computed) + 0#64)).value at x
    simpa only [BitVec.add_zero] using x
  exact Prod.ext low (Prod.ext y z)

theorem computed_point {l : Layout} {m : Arm64.Memory} {input : Fin 3 → Nat} {work : Fin 10 → Option Nat}
    {expected : Nat × Nat × Nat} (view : View l m input work) (calculated : output work = some expected) :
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
  change fieldValue m (l.work+336#64) = X at hX
  change fieldValue m (l.work+384#64) = Y at hY
  change fieldValue m (l.work+432#64) = Z at hZ
  simpa only [BitVec.add_assoc, show 336#64+48#64 = 384#64 from rfl, show 336#64+96#64 = 432#64 from rfl,
    hX,hY,hZ]

theorem original_point {l : Layout} {m original : Arm64.Memory} {work : Fin 10 → Option Nat}
    (view : View l m (inputValue l original) work) : pointValue m l.source = pointValue original l.source := by
  have a := view.source 0
  have b := view.source 1
  have c := view.source 2
  change fieldValue m (l.source+0#64) = fieldValue original (l.source+0#64) at a
  rw [BitVec.add_zero] at a
  exact Prod.ext a (Prod.ext b c)

theorem output_value {l : Layout} {m start : Arm64.Memory} {work : Fin 10 → Option Nat}
    (canonical : ∀ i, inputValue l start i < modulus)
    (visible : View l m (inputValue l start) work)
    (calculated : output work = some (coordinates (arithmetic (decode (readPoint start l.source))))) :
    let zero := inputValue l m 2 == 0
    pointValue (selectMemory m l.destination l.source (computedBase l) zero 18) l.destination =
      reference (readPoint start l.source) := by
  let p := readPoint start l.source
  have z : inputValue l start 2 = EthLib.Base.ByteOrder.ofLE p.z := by
    change fieldValue start (l.source+96#64) = EthLib.Base.ByteOrder.ofLE (readWords start (l.source+96#64)).bytes
    rw [Crypto.BlsFpNeg.ofLE_words]
    rfl
  have flag : (inputValue l m 2 == 0) = (EthLib.Base.ByteOrder.ofLE p.z == 0) :=
    congrArg (fun n : Nat => n == 0) ((visible.source 2).trans z)
  refine (chosen_point m l.destination l.source (computedBase l) (inputValue l m 2 == 0)).trans ?_
  rw [flag]
  have answer := reference_select p (input_canonical l start canonical)
  let raw := EthLib.Base.ByteOrder.ofLE p.z
  by_cases zero : raw = 0
  · have bit : (raw == 0) = true := beq_iff_eq.mpr zero
    change pointValue m (if raw == 0 then l.source else computedBase l) = reference p
    rw [if_pos bit]
    refine (original_point visible).trans ((point_value start l.source).trans ?_)
    exact (answer.trans (if_pos zero)).symm
  · have bit : (raw == 0) = false := beq_eq_false_iff_ne.mpr zero
    change pointValue m (if raw == 0 then l.source else computedBase l) = reference p
    simp only [bit, Bool.false_eq_true, if_false]
    exact (computed_point visible calculated).trans ((answer.trans (if_neg zero)).symm)

end Crypto.BlsG1Double
