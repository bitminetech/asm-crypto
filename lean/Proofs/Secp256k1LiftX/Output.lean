import Proofs.Secp256k1LiftX.Plan

namespace Crypto.Secp256k1.LiftX

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 16000

def pointBytes (m : Arm64.Memory) (p : BitVec 64) : Vector UInt8 96 :=
  toLE 32 (readLimbs m p).value ++ toLE 32 (readLimbs m (p + 32#64)).value ++
    toLE 32 (readLimbs m (p + 64#64)).value

def finalSlots (x : Nat) (keepY : Bool) :=
  setSlot (if keepY then throughParity x else afterCall x 7) .pointZ (montgomery 1)

private theorem coordinates (x : Nat) (b : Bool) :
    finalSlots x b .pointX = some (xMont x) ∧
    finalSlots x b .pointY = some (if b then yMont x else negative (yMont x)) ∧
    finalSlots x b .pointZ = some (montgomery 1) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl,rfl,rfl⟩
  · simp only [↓reduceIte]
    exact ⟨rfl,rfl,rfl⟩

private theorem read_point {w : WorkingMemory} {m : Arm64.Memory} {k : SlotValues} {x y : Nat}
    (holds : w.Holds m k) (px : k .pointX = some x) (py : k .pointY = some y)
    (pz : k .pointZ = some (montgomery 1)) :
    pointBytes m w.point.base = output x y := by
  unfold pointBytes output
  have hx : (readLimbs m w.point.base).value = x := by
    have addr : (w.slot .pointX).base = w.point.base :=
      show w.point.base + 0#64 = _ from BitVec.add_zero _
    rw [← addr]
    exact (holds .pointX _ px).1
  have hy : (readLimbs m (w.point.base + 32#64)).value = y := by
    exact (holds .pointY _ py).1
  have hz : (readLimbs m (w.point.base + 64#64)).value = montgomery 1 :=
    (holds .pointZ _ pz).1
  rw [hx,hy,hz]

theorem output_bytes {w : WorkingMemory} {m : Arm64.Memory} (x : Nat) (tag : UInt8)
    (holds : w.Holds m (finalSlots x (matching tag (yOrdinary x)))) :
    pointBytes m w.point.base = output (xMont x) (chosen tag x) := by
  obtain ⟨px,py,pz⟩ := coordinates x (matching tag (yOrdinary x))
  exact read_point holds px py pz

end Crypto.Secp256k1.LiftX
