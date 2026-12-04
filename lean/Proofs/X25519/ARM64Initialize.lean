import Proofs.X25519.ARM64Entry
import Proofs.X25519.ARM64ScalarFrame
import Proofs.X25519.LadderFunctional

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.X25519.Add (Words ofLE_words modulus)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells read_store)
open EthLib.Base.ByteOrder (ofLE)

def initialFieldMemory (memory : Arm64.Memory) (sp : BitVec 64) (u : Words) : Arm64.Memory :=
  let uCopy := storeWords memory (sp + 32) (maskCoordinateWords u)
  let x3 := storeWords uCopy (sp + 128) (maskCoordinateWords u)
  let z3 := storeWords x3 (sp + 160) ⟨1, 0, 0, 0⟩
  let x2 := storeWords z3 (sp + 64) ⟨1, 0, 0, 0⟩
  storeWords x2 (sp + 96) ⟨0, 0, 0, 0⟩

theorem initialized_field_memory (memory : Arm64.Memory) (sp : BitVec 64) (u : Words) :
    Initialized u.bytes (fieldImage (initialFieldMemory memory sp u) sp) := by
  let update := fieldImage (initialFieldMemory memory sp u) sp
  let initial := fieldImage memory sp
  let masked := (maskCoordinateWords u).bytes
  let one := (⟨1, 0, 0, 0⟩ : Words).bytes
  let zero := (⟨0, 0, 0, 0⟩ : Words).bytes
  have shape : update = ((((initial.store .u masked).store .x3 masked).store .z3 one).store .x2 one).store .z2 zero := by
    unfold update initial initialFieldMemory
    change fieldImage (storeWords (storeWords (storeWords (storeWords (storeWords memory
      (sp + BitVec.ofNat 64 Slot.u.offset) (maskCoordinateWords u))
      (sp + BitVec.ofNat 64 Slot.x3.offset) (maskCoordinateWords u))
      (sp + BitVec.ofNat 64 Slot.z3.offset) ⟨1, 0, 0, 0⟩)
      (sp + BitVec.ofNat 64 Slot.x2.offset) ⟨1, 0, 0, 0⟩)
      (sp + BitVec.ofNat 64 Slot.z2.offset) ⟨0, 0, 0, 0⟩) sp = _
    simp only [fieldImage_store]
    rfl
  have uValue : ofLE masked % modulus = decodeU u.bytes % modulus := by
    rw [ofLE_words, maskCoordinateWords_value]
  have oneValue : ofLE one % modulus = 1 := by decide +kernel
  have zeroValue : ofLE zero % modulus = 0 := by decide +kernel
  change Initialized u.bytes update
  rw [shape]
  constructor
  · change ofLE _ % modulus = _
    simpa only [FieldImage.store] using uValue
  · simp (config := {decide := true}) only [project, FieldImage.residues, FieldImage.store,
      LadderState.initial, uValue, oneValue, zeroValue, if_true, if_false]

theorem scalar_survives_initialization (memory : Arm64.Memory) (sp : BitVec 64) (u : Words) :
    readWords (initialFieldMemory memory sp u) sp = readWords memory sp := by
  let coord := maskCoordinateWords u
  let one : Words := ⟨1, 0, 0, 0⟩
  let zero : Words := ⟨0, 0, 0, 0⟩
  let a := storeWords memory (sp + BitVec.ofNat 64 Slot.u.offset) coord
  let b := storeWords a (sp + BitVec.ofNat 64 Slot.x3.offset) coord
  let c := storeWords b (sp + BitVec.ofNat 64 Slot.z3.offset) one
  let d := storeWords c (sp + BitVec.ofNat 64 Slot.x2.offset) one
  let e := storeWords d (sp + BitVec.ofNat 64 Slot.z2.offset) zero
  change readWords e sp = readWords memory sp
  apply readWords_of_cells
  intro j bound
  exact (store_keeps_scalar d sp .z2 zero j bound).trans
    ((store_keeps_scalar c sp .x2 one j bound).trans
      ((store_keeps_scalar b sp .z3 one j bound).trans
        ((store_keeps_scalar a sp .x3 coord j bound).trans
          (store_keeps_scalar memory sp .u coord j bound))))

end Crypto.X25519.Ladder.ARM64
