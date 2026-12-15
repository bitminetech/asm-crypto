import Proofs.Secp256k1LiftX.Slots

namespace Crypto.Secp256k1.LiftX

open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.P256.ModMul (radix referenceValue)

abbrev CallIndex := Fin 8

inductive Operation where
  | field (kind : FieldOp)
  | power
  deriving DecidableEq

inductive Operand where
  | slot (place : Slot)
  | encoding
  | seven
  | exponent
  deriving DecidableEq

structure Call where
  op : Operation
  left : Slot
  right : Operand
  result : Slot
  deriving DecidableEq

def plan : CallIndex → Call
  | 0 => ⟨.field .mul, .localX, .encoding, .pointX⟩
  | 1 => ⟨.field .mul, .pointX, .slot .pointX, .rightSide⟩
  | 2 => ⟨.field .mul, .rightSide, .slot .pointX, .temporary⟩
  | 3 => ⟨.field .add, .temporary, .seven, .rightSide⟩
  | 4 => ⟨.power, .rightSide, .exponent, .localY⟩
  | 5 => ⟨.field .mul, .localY, .slot .localY, .temporary⟩
  | 6 => ⟨.field .mul, .localY, .slot .rawOne, .temporary⟩
  | 7 => ⟨.field .sub, .zero, .slot .localY, .pointY⟩

def compute : Operation → Nat → Nat → Nat
  | .field kind => fieldValue kind prime
  | .power => Crypto.P256.ModPow.referenceValue prime

theorem compute_bound (op : Operation) (a b : Nat) : compute op a b < prime := by
  cases op with
  | field kind =>
    cases kind with
    | mul => exact product_range _ _
    | add | sub => exact Nat.mod_lt _ primePositive
  | power => exact Nat.mod_lt _ primePositive

def valueOf (known : SlotValues) : Operand → Option Nat
  | .slot slot => known slot
  | .encoding => some (radix ^ 2 % prime)
  | .seven => some (montgomery 7)
  | .exponent => some exponent

def left (x : Nat) : CallIndex → Nat
  | 0 => x
  | 1 => xMont x
  | 2 => square (xMont x)
  | 3 => cube x
  | 4 => rhsMont x
  | 5 | 6 => yMont x
  | 7 => 0

def right (x : Nat) : CallIndex → Nat
  | 0 => radix ^ 2 % prime
  | 1 | 2 => xMont x
  | 3 => montgomery 7
  | 4 => exponent
  | 5 | 7 => yMont x
  | 6 => 1

def result (x : Nat) : CallIndex → Nat
  | 0 => xMont x
  | 1 => square (xMont x)
  | 2 => cube x
  | 3 => rhsMont x
  | 4 => yMont x
  | 5 => square (yMont x)
  | 6 => yOrdinary x
  | 7 => negative (yMont x)

def staged (x : Nat) := setSlot initialSlots .localX x

def written (x : Nat) (k : SlotValues) (i : CallIndex) : SlotValues :=
  setSlot k (plan i).result (result x i)

def throughRoot (x : Nat) :=
  written x (written x (written x (written x (written x (written x (staged x) 0) 1) 2) 3) 4) 5

def throughParity (x : Nat) :=
  setSlot (written x (setSlot (throughRoot x) .rawOne 1) 6) .pointY (yMont x)

def before (x : Nat) : CallIndex → SlotValues
  | 0 => staged x
  | 1 => written x (staged x) 0
  | 2 => written x (written x (staged x) 0) 1
  | 3 => written x (written x (written x (staged x) 0) 1) 2
  | 4 => written x (written x (written x (written x (staged x) 0) 1) 2) 3
  | 5 => written x (written x (written x (written x (written x (staged x) 0) 1) 2) 3) 4
  | 6 => setSlot (throughRoot x) .rawOne 1
  | 7 => setSlot (throughParity x) .zero 0

def afterCall (x : Nat) (i : CallIndex) := written x (before x i) i

set_option maxRecDepth 20000

theorem plan_values (x : Nat) (i : CallIndex) :
    before x i (plan i).left = some (left x i) ∧
    valueOf (before x i) (plan i).right = some (right x i) ∧
    compute (plan i).op (left x i) (right x i) = result x i := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl⟩

theorem plan_separated : ∀ i : CallIndex, (plan i).left ≠ (plan i).result ∧
    (plan i).right ≠ .slot (plan i).result := by decide +kernel

theorem afterCall_written {work : WorkingMemory} (valid : work.Valid) {mem : Arm64.Memory}
    (x : Nat) (i : CallIndex) (beforeHeld : work.Holds mem (before x i))
    (w : Crypto.P256.ModAdd.Words)
    (value : w.value = compute (plan i).op (left x i) (right x i)) :
    work.Holds (Crypto.P256.ModAdd.ARM64.writeLimbs mem (work.slot (plan i).result).base w)
      (afterCall x i) := by
  have eq := (plan_values x i).2.2
  exact record_word valid mem beforeHeld _ w (value.trans eq) (eq ▸ compute_bound _ _ _)

end Crypto.Secp256k1.LiftX
