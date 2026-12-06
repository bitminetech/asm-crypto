import Proofs.BlsG2Add.Representation

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG2Add

open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (Coordinates Pair pointRegion pointValue)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def wordAt (m : Arm64.Memory) (p : Word) (i : Nat) : Word := m.read64 (p + BitVec.ofNat 64 (8 * i))

private theorem component_agrees {before after : Arm64.Memory} {p q : Word}
    (same : ∀ i : Fin 36, wordAt before p i.val = wordAt after q i.val) (i : Fin 6) :
    readWords before (p + BitVec.ofNat 64 (48 * i.val)) =
      readWords after (q + BitVec.ofNat 64 (48 * i.val)) := by
  have atLane (j : Fin 6) :
      before.read64 ((p + BitVec.ofNat 64 (48*i.val)) + BitVec.ofNat 64 (8*j.val)) =
        after.read64 ((q + BitVec.ofNat 64 (48*i.val)) + BitVec.ofNat 64 (8*j.val)) := by
    have k : 6*i.val+j.val < 36 := by have := i.isLt; have := j.isLt; omega
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add]
    rw [show 48*i.val+8*j.val = 8*(6*i.val+j.val) by omega]
    exact same ⟨_,k⟩
  unfold readWords
  congr 1
  · simpa only [Fin.val_zero,Nat.mul_zero,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using atLane 0
  · exact atLane 1
  · exact atLane 2
  · exact atLane 3
  · exact atLane 4
  · exact atLane 5

theorem point_agrees {before after : Arm64.Memory} {p q : Word}
    (same : ∀ i : Fin 36, wordAt before p i.val = wordAt after q i.val) :
    pointValue before p = pointValue after q := by
  have component (i : Fin 6) :=
    congrArg Crypto.BlsFpNeg.Words.value (component_agrees same i)
  have x0 := component 0
  simp only [Fin.val_zero,Nat.mul_zero,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at x0
  unfold pointValue readFp2 Crypto.BlsFp2Add.Coefficients.values
  simp only [BitVec.add_assoc,show 96#64+48#64 = 144#64 from rfl,show 192#64+48#64 = 240#64 from rfl]
  exact Prod.ext (Prod.ext x0 (component 1)) (Prod.ext (Prod.ext (component 2) (component 3))
    (Prod.ext (component 4) (component 5)))

theorem memory_point_agrees {start out : Arm64.Memory} {src : Word} (valid : (pointRegion src).Valid)
    (same : ∀ p, (pointRegion src).Contains p → out.cells p = start.cells p) :
    pointValue out src = pointValue start src := by
  apply point_agrees
  intro i
  unfold wordAt
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply same
  exact caller_region_contains_offset _ valid _ (by change (8 * Fin.val i + Fin.val j : Nat) < 288; have := i.isLt; have := j.isLt; omega)

theorem output_selected {m start : Arm64.Memory} {dst p q d g inf : Word}
    {pZero qZero sameX sameY : Bool}
    (infinityWords : pointValue start inf = infinity)
    (written : ∀ i : Fin 36, wordAt m dst i.val =
      selectedWord pZero qZero sameX sameY (wordAt start p i.val) (wordAt start q i.val)
        (wordAt start d i.val) (wordAt start g i.val) (wordAt start inf i.val)) :
    pointValue m dst =
      select pZero qZero sameX sameY (pointValue start p) (pointValue start q)
        (pointValue start d) (pointValue start g) := by
  unfold select
  cases pZero <;> cases qZero <;> cases sameX <;> cases sameY <;>
    simp only [if_true, Bool.false_eq_true, if_false]
  all_goals
    try rw [← infinityWords]
    apply point_agrees
    intro i
    simpa only [selectedWord_eq,if_true,Bool.false_eq_true,if_false] using written i

def genericBase (l : Layout) : Word := l.work + 768#64

theorem computed_point {l : Layout} {m : Arm64.Memory} {first second : Fin 3 → Pair}
    {work : Fin 11 → Option Pair} {expected : Coordinates}
    (view : View l m first second work) (calculated : result work = some expected) :
    pointValue m (genericBase l) = expected := by
  cases x : work 8 <;> cases y : work 9 <;> cases z : work 10 <;>
    simp [result,x,y,z] at calculated
  rename_i X Y Z
  have same : (X,Y,Z) = expected := calculated
  rw [← same]
  have hX := view.initialized _ _ x
  have hY := view.initialized _ _ y
  have hZ := view.initialized _ _ z
  change (readFp2 m (l.work + 768#64)).values = X at hX
  change (readFp2 m (l.work + 864#64)).values = Y at hY
  change (readFp2 m (l.work + 960#64)).values = Z at hZ
  simp only [pointValue,genericBase,BitVec.add_assoc,show 768#64+96#64 = 864#64 from rfl,
    show 768#64+192#64 = 960#64 from rfl,hX,hY,hZ]

end Crypto.BlsG2Add
