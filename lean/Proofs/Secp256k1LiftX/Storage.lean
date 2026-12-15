import Proofs.Secp256k1LiftX.Plan

namespace Crypto.Secp256k1.LiftX

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 18000

structure Storage where
  work : WorkingMemory
  nested : Region
  saved : Region
  stack : Region
  table : Region
  seven : Region
  exp : Region

def Storage.operand (d : Storage) : Operand → Region
  | .slot place => d.work.slot place
  | .encoding => regionSlice d.table 72 32
  | .seven => d.seven
  | .exponent => d.exp

structure Storage.Valid (d : Storage) : Prop where
  work : d.work.Valid
  table : d.table.Valid
  seven : d.seven.Valid
  exp : d.exp.Valid
  tableSize : d.table.bytes = 104
  sevenSize : d.seven.bytes = 32
  expSize : d.exp.bytes = 32
  nested : ∀ p, d.nested.Contains p → d.stack.Contains p
  locals : ∀ p, d.work.locals.Contains p → d.stack.Contains p
  saved : ∀ p, d.saved.Contains p → d.stack.Contains p
  nestedLocals : d.nested.Disjoint d.work.locals
  nestedSaved : d.nested.Disjoint d.saved
  localsSaved : d.work.locals.Disjoint d.saved
  stackPoint : d.stack.Disjoint d.work.point
  stackTable : d.stack.Disjoint d.table
  stackSeven : d.stack.Disjoint d.seven
  stackExp : d.stack.Disjoint d.exp
  pointTable : d.work.point.Disjoint d.table
  pointSeven : d.work.point.Disjoint d.seven
  pointExp : d.work.point.Disjoint d.exp

def Storage.Unchanged (d : Storage) (m initial : Arm64.Memory) : Prop :=
  ∀ p, ¬d.stack.Contains p → ¬d.work.point.Contains p → m.cells p = initial.cells p

structure Storage.Frame (d : Storage) (m initial saved : Arm64.Memory) : Prop where
  unchanged : d.Unchanged m initial
  spills : ∀ p, d.saved.Contains p → m.cells p = saved.cells p

def Storage.Modifies (d : Storage) (m old : Arm64.Memory) (slot : Slot) : Prop :=
  ∀ p, ¬d.nested.Contains p → ¬(d.work.slot slot).Contains p → m.cells p = old.cells p

variable {d : Storage} {m old initial saved : Arm64.Memory}

theorem Storage.Valid.nestedSlot (h : d.Valid) (slot : Slot) :
    d.nested.Disjoint (d.work.slot slot) := by
  refine disjoint_subsets (a := d.nested) ?_ (fun _ a => a) (h.work.slot_inside slot)
  cases slot.owner
  · exact h.nestedLocals
  · exact disjoint_subsets h.stackPoint h.nested (fun _ a => a)

theorem Storage.Valid.slotOutside (h : d.Valid) (slot : Slot) (p : BitVec 64)
    (stack : ¬d.stack.Contains p) (point : ¬d.work.point.Contains p) : ¬(d.work.slot slot).Contains p := by
  intro inside
  have buffer := h.work.slot_inside slot p inside
  cases e : slot.owner <;> rw [e] at buffer
  · exact stack (h.locals p buffer)
  · exact point buffer

theorem Storage.Valid.slotSaved (h : d.Valid) (slot : Slot) :
    (d.work.slot slot).Disjoint d.saved := by
  intro p hit
  have buffer := h.work.slot_inside slot p hit.1
  cases e : slot.owner <;> rw [e] at buffer
  · exact h.localsSaved p ⟨buffer, hit.2⟩
  · exact h.stackPoint p ⟨h.saved p hit.2, buffer⟩

theorem Storage.Frame.update (h : d.Valid) (prev : d.Frame old initial saved) {slot : Slot}
    (write : d.Modifies m old slot) : d.Frame m initial saved := by
  constructor
  · intro p stack point
    exact (write p (fun a => stack (h.nested p a)) (h.slotOutside slot p stack point)).trans
      (prev.unchanged p stack point)
  · intro p spill
    exact (write p (fun a => h.nestedSaved p ⟨a,spill⟩) (fun a => h.slotSaved slot p ⟨a,spill⟩)).trans
      (prev.spills p spill)

theorem Storage.Modifies.words (h : d.Valid) {slot : Slot} (change : d.Modifies m old slot)
    {other : Slot} (ne : slot ≠ other) : d.work.words m other = d.work.words old other := by
  have keep := read_limbs_on (h.work.slot other) (left := m) (right := old)
    (fun p a => change p (fun b => h.nestedSlot other p ⟨b,a⟩)
      (fun b => h.work.disjoint ne p ⟨b,a⟩)) 0 (by change 32 ≤ 32; decide)
  simpa only [WorkingMemory.words,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using keep

theorem Storage.Modifies.record (h : d.Valid) {slot : Slot} (change : d.Modifies m old slot)
    {k : SlotValues} (prev : d.work.Holds old k) {n : Nat}
    (value : (d.work.words m slot).value = n) (bound : n < prime) :
    d.work.Holds m (setSlot k slot n) := by
  intro other v found
  by_cases eq : other = slot
  · subst other
    simp only [setSlot,if_true,Option.some.injEq] at found
    exact found ▸ And.intro value bound
  · simp only [setSlot, if_neg eq] at found
    rw [change.words h (Ne.symm eq)]
    exact prev _ _ found

theorem Storage.write (h : d.Valid) (slot : Slot) (words : Words)
    (scratch : ∀ p, ¬d.nested.Contains p → m.cells p = old.cells p) :
    d.Modifies (writeLimbs m (d.work.slot slot).base words) old slot := by
  intro p nested outside
  have gap := caller_outside_delta _ (h.work.slot slot) p outside
  exact (writeWords_outside _ _ _ 4 p gap).trans (scratch p nested)

theorem Storage.Modifies.completed (h : d.Valid) (i : CallIndex) (x : Nat)
    (change : d.Modifies m old (plan i).result) (prev : d.work.Holds old (before x i))
    (value : (d.work.words m (plan i).result).value = compute (plan i).op (left x i) (right x i)) :
    d.work.Holds m (afterCall x i) := by
  have eq := (plan_values x i).2.2
  exact change.record h prev (value.trans eq) (eq ▸ compute_bound _ _ _)

end Crypto.Secp256k1.LiftX
