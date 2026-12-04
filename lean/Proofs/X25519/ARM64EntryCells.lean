import Proofs.X25519.ARM64CallerBody

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.X25519.Invert.ARM64 (storeWords_eq)

attribute [local irreducible] storeWords

private theorem store_outside (m : Arm64.Memory) (dest : BitVec 64) (words : Words) (p : BitVec 64)
    (outside : 32 ≤ (p - dest).toNat) : (storeWords m dest words).cells p = m.cells p := by
  rw [storeWords_eq]
  exact writeWords_outside _ _ _ _ _ outside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem initial_field_frame (m : Arm64.Memory) (u : Words) (sp p : BitVec 64)
    (outside : ∀ off : Nat, off + 32 ≤ 512 → 32 ≤ (p - (sp + BitVec.ofNat 64 off)).toNat) :
    (initialFieldMemory m sp u).cells p = m.cells p := by
  let w := maskCoordinateWords u
  let d := storeWords m (sp + 32) w
  let e := storeWords d (sp + 128) w
  let f := storeWords e (sp + 160) ⟨1, 0, 0, 0⟩
  let g := storeWords f (sp + 64) ⟨1, 0, 0, 0⟩
  let h := storeWords g (sp + 96) ⟨0, 0, 0, 0⟩
  unfold initialFieldMemory
  change h.cells p = m.cells p
  calc
    h.cells p = g.cells p := store_outside g (sp + 96) ⟨0, 0, 0, 0⟩ p (outside 96 (by decide))
    _ = f.cells p := store_outside f (sp + 64) ⟨1, 0, 0, 0⟩ p (outside 64 (by decide))
    _ = e.cells p := store_outside e (sp + 160) ⟨1, 0, 0, 0⟩ p (outside 160 (by decide))
    _ = d.cells p := store_outside d (sp + 128) w p (outside 128 (by decide))
    _ = m.cells p := store_outside m (sp + 32) w p (outside 32 (by decide))

theorem EntryEffect.keeps_cells {s : Arm64.State} (e : EntryEffect s) (p : BitVec 64)
    (outside : ∀ off : Nat, off + 32 ≤ 512 → 32 ≤ (p - (s.sp + BitVec.ofNat 64 off)).toNat) :
    (pointEntry s).mem.cells p = s.mem.cells p := by
  have base : 32 ≤ (p - s.sp).toNat := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 (by decide)
  rw [e.memory]
  let clamped := clampWords (Crypto.X25519.Add.ARM64.readWords s.mem (s.readReg64 .x0))
  let input := Crypto.X25519.Add.ARM64.readWords (scalarEntry s).mem (s.readReg64 .x1)
  exact (initial_field_frame (storeWords s.mem s.sp clamped) input s.sp p outside).trans
    (store_outside s.mem s.sp clamped p base)

theorem Caller.entry_keeps_outside {base : BitVec 64} (c : Caller base) (p : BitVec 64)
    (outside : ¬ (stackAllocation c.cpu).Contains p) :
    c.body.mem.cells p = c.cpu.mem.cells p := by
  have frame := c.start
  have entry := entry_effect _ c.entry_grants
  have notSaved : ¬ (saves c.cpu).Contains p := by
    intro inside
    exact outside (regionSlice_inside _ 736 96 c.stack_valid (by change 736 + 96 ≤ 832; decide) _ inside)
  have saveValid : (saves c.cpu).Valid := regionSlice_valid _ _ _ c.stack_valid (by change 736 + 96 ≤ 832; decide)
  have apartSave := caller_outside_delta _ saveValid p notSaved
  rw [saved_base] at apartSave
  refine (entry.keeps_cells p ?_).trans (frame.keeps_bytes p apartSave)
  · intro off fit
    have slotValid := regionSlice_valid (stackAllocation c.cpu) (224 + off) 32 c.stack_valid (by change 224 + off + 32 ≤ 832; omega)
    have absent : ¬ (regionSlice (stackAllocation c.cpu) (224 + off) 32).Contains p := by
      intro hit
      exact outside (regionSlice_inside _ (224 + off) 32 c.stack_valid (by change 224 + off + 32 ≤ 832; omega) _ hit)
    have notSlot := caller_outside_delta _ slotValid p absent
    have localBase := variable_base c.cpu
    change (stackAllocation c.cpu).base + BitVec.ofNat 64 224 = _ at localBase
    unfold regionSlice at notSlot
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, localBase, ← show (prologue c.cpu).sp = c.cpu.sp - 608#64 from frame.stack] at notSlot
    exact notSlot

end Crypto.X25519.Ladder.ARM64
