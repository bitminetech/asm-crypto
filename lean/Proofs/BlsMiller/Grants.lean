import Proofs.BlsMiller.Footprint
import Proofs.ARM64.ImportedCallerEntry

set_option autoImplicit false
set_option maxRecDepth 17000
namespace Crypto.BlsMiller

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

/-- No arithmetic call takes the line output as an input. -/
def Stage.sources (s : Stage) : Bool :=
  decide (s.left.bank ≠ .line ∧ s.right.bank ≠ .line)

def Schedule.checked (c : Schedule) : Schedule :=
  ⟨fun start s site => c.grant start s site && s.sources, c.next⟩

theorem Schedule.checked_valid {c : Schedule} {plan : List (Stage × Nat)} {start stop : Nat}
    (ok : c.valid plan start stop = true) (src : (plan.map Prod.fst).all Stage.sources = true) :
    c.checked.valid plan start stop = true := by
  induction plan generalizing start with
  | nil => exact ok
  | cons h t ih =>
    obtain ⟨s,k⟩ := h
    simp only [Schedule.valid, List.map_cons, List.all_cons, Bool.and_eq_true] at ok src ⊢
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨ok.1,src.1⟩, ih ok.2 src.2⟩

theorem Schedule.checked_grant {c : Schedule} {s : Stage} {start site : Nat}
    (ok : c.checked.grant start s site = true) :
    c.grant start s site = true ∧ s.left.bank ≠ .line ∧ s.right.bank ≠ .line := by
  simpa only [checked,Stage.sources,Bool.and_eq_true,decide_eq_true_eq] using ok

def inputOrStack (l : Layout) (own : Nat) (p : Word) :=
  externalInput l p ∨ (l.bank .state).Contains p ∨ (l.stack own).Contains p

abbrev Allows (f : Word → Prop) (r : Region) := ∀ p, r.Contains p → f p

structure Grants (l : Layout) (own : Nat) (read write : Word → Prop) : Prop where
  space : Space l own
  reads : ∀ p, inputOrStack l own p → read p
  writes : ∀ p, owned l own p → write p

variable {l : Layout} {own length gap : Nat} {read write : Word → Prop} {k : Slot}

theorem Grants.read_slot (g : Grants l own read write)
    (fit : l.fits k) (src : k.bank ≠ .line) : Allows read (l.slot k) := by
  intro p hit
  have h := Layout.inside g.space.valid fit p hit
  apply g.reads
  generalize k.bank = b at h src
  cases b with
  | state => exact .inr (.inl h)
  | affine => exact .inl (.inr h)
  | work => exact .inr (.inr (g.space.toGeometry.work_inside g.space.toExtents p h))
  | line => contradiction

theorem Grants.read_scalar (g : Grants l own read write) (y : Bool) : Allows read (scalarSlot l y) :=
  fun p hit => g.reads p (.inl (.inl (scalar_inside g.space.valid y p hit)))

theorem Grants.write_slot (g : Grants l own read write)
    (fit : l.fits k) (w : k.bank ≠ .affine) : Allows write (l.slot k) :=
  fun p hit => g.writes p (g.space.owned_slot fit w p hit)

theorem Grants.below (g : Grants l own read write) (fit : length + gap ≤ l.spill.bytes)
    (pos : 0 < length) :
    Allows read (below l length gap) ∧ Allows write (below l length gap) :=
  ⟨fun p h => g.reads p (.inr (.inr (g.space.below_stack fit pos p h))),
   fun p h => g.writes p (.inr (.inr (g.space.below_stack fit pos p h)))⟩

structure Aligned (l : Layout) : Prop where
  bank : ∀ b, (l.bank b).base.toNat % 8 = 0
  scalar : l.p.toNat % 8 = 0
  work : l.work.toNat % 16 = 0

theorem Aligned.slot (a : Aligned l) (k : Slot) : (l.slot k).base.toNat % 8 = 0 := by
  change ((l.bank k.bank).base + BitVec.ofNat 64 (96*k.index)).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, a.bank, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

theorem Aligned.component (a : Aligned l) (y : Bool) :
    (scalarSlot l y).base.toNat % 8 = 0 := by
  change (l.p + BitVec.ofNat 64 (if y then 48 else 0)).toNat % 8 = 0
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, a.scalar]
  cases y <;> decide

abbrev MemoryGrants (l : Layout) (own : Nat) (m : Arm64.Memory) :=
  Grants l own (fun p => m.canRead p 1 = true) (fun p => m.canWrite p 1 = true)

theorem word_reads {m : Arm64.Memory} {r : Region} {n : Nat} (v : r.Valid)
    (g : Allows (fun p => m.canRead p 1 = true) r) (fits : 8 * n ≤ r.bytes) (i : Fin n) :
    m.canRead (r.base + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
  caller_region_read _ _ v g _ _ (by omega)

theorem word_writes {m : Arm64.Memory} {r : Region} {n : Nat} (v : r.Valid)
    (g : Allows (fun p => m.canWrite p 1 = true) r) (fits : 8 * n ≤ r.bytes) (i : Fin n) :
    m.canWrite (r.base + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
  caller_region_write _ _ v g _ _ (by omega)

#print axioms Schedule.checked_valid
#print axioms Schedule.checked_grant
#print axioms Grants.read_slot
#print axioms Grants.read_scalar
#print axioms Grants.write_slot
#print axioms Grants.below
#print axioms Aligned.slot
#print axioms Aligned.component
#print axioms word_reads
#print axioms word_writes

end Crypto.BlsMiller
