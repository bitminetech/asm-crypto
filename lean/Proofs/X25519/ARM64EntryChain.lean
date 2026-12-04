import Proofs.X25519.ARM64Initialize
import Proofs.X25519.ARM64Loop

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)

def scalarEntry (s : Arm64.State) : Arm64.State := runDecoded loadScalar s

def coordinateEntry (s : Arm64.State) : Arm64.State := runDecoded loadCoordinate (scalarEntry s)

def pointEntry (s : Arm64.State) : Arm64.State := runDecoded initializePoints (coordinateEntry s)

structure EntryGrants (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  scalarRead : blockRead s.mem (s.readReg64 .x0)
  scalarWrite : blockWrite s.mem s.sp
  coordinateRead : blockRead (scalarEntry s).mem ((scalarEntry s).readReg64 .x1)
  saveU : blockWrite (scalarEntry s).mem ((scalarEntry s).sp + 32)
  saveX3 : blockWrite (scalarEntry s).mem ((scalarEntry s).sp + 128)
  saveZ3 : blockWrite (coordinateEntry s).mem ((coordinateEntry s).sp + 160)
  saveX2 : blockWrite (coordinateEntry s).mem ((coordinateEntry s).sp + 64)
  saveZ2 : blockWrite (coordinateEntry s).mem ((coordinateEntry s).sp + 96)

structure EntryEffect (s : Arm64.State) : Prop where
  stack : (pointEntry s).sp = s.sp
  pc : (pointEntry s).pc = s.pc + 96
  status : (pointEntry s).status = s.status
  counter : (pointEntry s).readReg64 .x21 = 254
  previous : (pointEntry s).readReg64 .x22 = 0
  destination : (pointEntry s).readReg64 .x20 = s.readReg64 .x2
  coordinate : (scalarEntry s).mem =
    storeWords s.mem s.sp (clampWords (readWords s.mem (s.readReg64 .x0)))
  memory : (pointEntry s).mem = initialFieldMemory
    (storeWords s.mem s.sp (clampWords (readWords s.mem (s.readReg64 .x0)))) s.sp
    (readWords (scalarEntry s).mem (s.readReg64 .x1))

theorem entry_effect (s : Arm64.State) (grants : EntryGrants s) : EntryEffect s := by
  obtain ⟨scalarMem, scalarStack, scalarDest, scalarU, scalarStatus, scalarPC⟩ :=
    scalar_copy s grants.aligned grants.scalarRead grants.scalarWrite
  change (scalarEntry s).sp = s.sp at scalarStack
  have scalarAligned : (scalarEntry s).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [scalarStack]
    exact grants.aligned
  obtain ⟨coordMem, coordStack, coordDest, coordStatus, coordPC⟩ :=
    coordinate_copy (scalarEntry s) scalarAligned grants.coordinateRead grants.saveU grants.saveX3
  change (coordinateEntry s).sp = (scalarEntry s).sp at coordStack
  have coordAligned : (coordinateEntry s).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [coordStack]
    exact scalarAligned
  obtain ⟨pointMem, pointStack, pointDest, counter, previous, pointStatus, pointPC⟩ :=
    initialize_points (coordinateEntry s) coordAligned grants.saveZ3 grants.saveX2 grants.saveZ2
  change (pointEntry s).sp = (coordinateEntry s).sp at pointStack
  change (pointEntry s).mem = pointValues (coordinateEntry s) at pointMem
  change (pointEntry s).pc = (coordinateEntry s).pc + 36 at pointPC
  change (coordinateEntry s).pc = (scalarEntry s).pc + 28 at coordPC
  change (scalarEntry s).pc = s.pc + 32 at scalarPC
  refine ⟨pointStack.trans (coordStack.trans scalarStack), ?_,
    pointStatus.trans (coordStatus.trans scalarStatus), counter, previous,
    pointDest.trans (coordDest.trans scalarDest), scalarMem, ?_⟩
  · rw [pointPC, coordPC, scalarPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change (scalarEntry s).mem = _ at scalarMem
    change (scalarEntry s).readReg64 .x1 = _ at scalarU
    change (coordinateEntry s).mem = _ at coordMem
    rw [pointMem]
    unfold pointValues initialFieldMemory
    rw [coordStack, coordMem, scalarStack, scalarU]
    rw [scalarMem]

theorem EntryEffect.initialized {s : Arm64.State} (effect : EntryEffect s)
    (apart : ∀ j < 32, 32 ≤ ((s.readReg64 .x1 + BitVec.ofNat 64 j) - s.sp).toNat) :
    Initialized (readWords s.mem (s.readReg64 .x1)).bytes
      (fieldImage (pointEntry s).mem (pointEntry s).sp) := by
  have preserved : readWords (scalarEntry s).mem (s.readReg64 .x1) = readWords s.mem (s.readReg64 .x1) := by
    apply Crypto.X25519.Invert.ARM64.readWords_of_cells
    intro j bound
    rw [effect.coordinate, Crypto.X25519.Invert.ARM64.storeWords_eq]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (apart j bound)
  rw [effect.memory, effect.stack, preserved]
  exact initialized_field_memory _ _ _

private theorem readWords_wordAt (m : Arm64.Memory) (p : BitVec 64) (i : Fin 4) :
    wordAt (readWords m p) i = m.read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by
    have bound := i.isLt
    omega
  rcases cases with h | h | h | h <;>
    simp (config := {decide := true}) only [wordAt, h, readWords, Nat.reduceMul,
      BitVec.ofNat_eq_ofNat, BitVec.add_zero]

set_option maxHeartbeats 2000000 in
theorem EntryEffect.scalar_word {s : Arm64.State} (effect : EntryEffect s) (i : Fin 4) :
    (pointEntry s).mem.read64 ((pointEntry s).sp + BitVec.ofNat 64 (8 * i.val)) =
      scalarLimb (decodeScalar (readWords s.mem (s.readReg64 .x0)).bytes) i.val := by
  rw [clampWords_limb, effect.stack, effect.memory]
  have stored := (scalar_survives_initialization
    (storeWords s.mem s.sp (clampWords (readWords s.mem (s.readReg64 .x0)))) s.sp
    (readWords (scalarEntry s).mem (s.readReg64 .x1))).trans
      (Crypto.X25519.Invert.ARM64.read_store _ _ _)
  rw [← readWords_wordAt, stored]

theorem EntryEffect.loop_start {base : BitVec 64} {s : Arm64.State}
    (effect : EntryEffect s)
    (pc : s.pc = base + 32)
    (ready : WorkReady base (pointEntry s))
    (swaps : swapCodeLoaded base (pointEntry s))
    (stack : (⟨s.sp, 512⟩ : Crypto.Baseline.Region).Valid)
    (read : blockRead (pointEntry s).mem s.sp) :
    LoopStart base (decodeScalar (readWords s.mem (s.readReg64 .x0)).bytes) 254 false (pointEntry s) := by
  refine ⟨?_, effect.counter, effect.previous, ready, swaps, ?_, ?_, effect.scalar_word⟩
  · rw [effect.pc, pc, BitVec.add_assoc]
    rfl
  · rwa [effect.stack]
  · intro i
    rw [effect.stack, Nat.mul_comm]
    exact read i

end Crypto.X25519.Ladder.ARM64
