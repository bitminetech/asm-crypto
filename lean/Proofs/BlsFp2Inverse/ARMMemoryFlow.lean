import Proofs.BlsFp2Inverse.ARMInvocation

namespace Crypto.BlsFp2Inverse.ARM64

open Crypto.Baseline
open Crypto.BlsFp2Mul (fieldValue fieldRegion read_field_agree)
open Crypto.BlsFpNeg (Words modulus)
open EthLib.Base.ByteOrder (ofLE)

def valueAt (l : Layout) (m : Arm64.Memory) (slot : Slot) : Nat :=
  if slot.tracked then fieldValue m (slot.area l).base else 0

structure MemoryStep (l : Layout) (spill : Region) (site : Site)
    (before after : Arm64.Memory) : Prop where
  value : fieldValue after (site.destination.area l).base = site.value (valueAt l before)
  frame : ∀ p, ¬(site.destination.area l).Contains p → ¬spill.Contains p → after.cells p = before.cells p

theorem memory_step_values {l : Layout} (valid : l.Valid) {spill : Region}
    (spillApart : ∀ slot : Slot, slot.tracked → (slot.area l).Disjoint spill)
    {site : Site} {before after : Arm64.Memory} (step : MemoryStep l spill site before after) :
    CallValues site (valueAt l before) (valueAt l after) := by
  constructor
  · rw [valueAt, if_pos (tracked_destination site)]
    exact step.value
  · intro slot neq
    by_cases tracked : slot.tracked
    · simp only [valueAt, tracked, if_true]
      apply congrArg Words.value
      have shape : slot.area l = fieldRegion (slot.area l).base := by cases slot <;> rfl
      have size : (fieldRegion (slot.area l).base).Valid := shape ▸ slot_valid valid slot tracked
      apply read_field_agree _ size
      intro p inside
      have insideSlot : (slot.area l).Contains p := shape.symm ▸ inside
      exact step.frame p (fun write => slots_apart valid slot site.destination tracked
        (tracked_destination site) neq p ⟨insideSlot, write⟩)
        (fun spilled => spillApart slot tracked p ⟨insideSlot, spilled⟩)
    · simp only [valueAt, tracked, if_false]

inductive MemoryRun (l : Layout) (spill : Region) : Arm64.Memory → List Site → Arm64.Memory → Prop where
  | done (m : Arm64.Memory) : MemoryRun l spill m [] m
  | cons {m middle out : Arm64.Memory} {site : Site} {tail : List Site}
      (one : MemoryStep l spill site m middle) (rest : MemoryRun l spill middle tail out) :
      MemoryRun l spill m (site :: tail) out

theorem memory_run_values {l : Layout} (valid : l.Valid) {spill : Region}
    (apart : ∀ slot : Slot, slot.tracked → (slot.area l).Disjoint spill)
    {m out : Arm64.Memory} {run : List Site} (walk : MemoryRun l spill m run out) :
    valueAt l out = run.foldl (fun values site => site.update values) (valueAt l m) := by
  induction walk with
  | done => rfl
  | cons one rest ih =>
    rw [List.foldl_cons, ← (memory_step_values valid apart one).result]
    exact ih

theorem memory_reference {l : Layout} (valid : l.Valid) {spill : Region}
    (apart : ∀ slot : Slot, slot.tracked → (slot.area l).Disjoint spill)
    {m out : Arm64.Memory} (walk : MemoryRun l spill m sites out)
    (input : Crypto.BlsFp2Add.Element)
    (lo : valueAt l m (.input 0) = ofLE input.c0) (hi : valueAt l m (.input 48) = ofLE input.c1)
    (canonical0 : ofLE input.c0 < modulus) (canonical1 : ofLE input.c1 < modulus) :
    (fieldValue out ((Slot.output 0).area l).base, fieldValue out ((Slot.output 48).area l).base) =
      reference input := by
  have lowTracked : (Slot.output 0).tracked := by decide
  have highTracked : (Slot.output 48).tracked := by decide
  have result := run_reference input (valueAt l m) lo hi canonical0 canonical1
  change ((sites.foldl (fun values site => site.update values) (valueAt l m)) (.output 0),
    (sites.foldl (fun values site => site.update values) (valueAt l m)) (.output 48)) = _ at result
  rw [← memory_run_values valid apart walk] at result
  simpa only [valueAt, lowTracked, highTracked, if_true] using result

end Crypto.BlsFp2Inverse.ARM64
