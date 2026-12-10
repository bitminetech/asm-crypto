import Proofs.BlsG1Uncompress.RISCVCallerImage

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_read restricted_write)

def finiteScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (scope base s).shared p ∨ (captureSavedRegion s).Contains p
  exclusive p := ((callerStack s).Contains p ∧ ¬(captureSavedRegion s).Contains p) ∨ (callerOutput s).Contains p

theorem finite_scope_exclusive {base : Addr} {s : CPU} {p : Addr} (h : (finiteScope base s).exclusive p) :
    (scope base s).exclusive p := h.elim (fun a => Or.inl a.1) Or.inr

theorem finite_scope_protected {base : Addr} {s : CPU} (memory : CallerMemory s) (p : Addr) :
    (finiteScope base s).protected p ↔ (scope base s).protected p := by
  constructor
  · rintro ((shared | saved) | held)
    · exact Or.inl shared
    · exact Or.inr (Or.inl (saved_in_caller_stack memory p saved))
    · exact Or.inr (finite_scope_exclusive held)
  · rintro (shared | (stack | output))
    · exact Or.inl (Or.inl shared)
    · by_cases saved : (captureSavedRegion s).Contains p
      · exact Or.inl (Or.inr saved)
      · exact Or.inr (Or.inl ⟨stack, saved⟩)
    · exact Or.inr (Or.inr output)

noncomputable abbrev finiteReady (base : Addr) (s : CPU) : CPU := finiteEntry (proofView base s)

noncomputable abbrev finiteView (base : Addr) (s : CPU) : CPU :=
  view (finiteScope base s) (finiteReady base s)

theorem finite_work_below_saved {s u : CPU} (h : CallerMemory s)
    (stack : u.reg 2#5 = s.reg 2#5 - 320#64) (below above : Nat) (down : below ≤ 1216) (up : above ≤ 208)
    (p : Addr) (hit : (Region.mk (u.reg 2#5 - BitVec.ofNat 64 below) (below + above)).Contains p) :
    ¬(captureSavedRegion s).Contains p := by
  have initial := h.room
  have under : (u.reg 2#5).toNat = (s.reg 2#5).toNat - 320 := by
    rw [stack, Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub _ (by omega)]
  have low := Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub below (show below ≤ (u.reg 2#5).toNat by omega)
  rw [under] at low
  simp only [Region.Contains, low] at hit
  intro saved
  rw [Region.Contains, saved_region_base h] at saved
  omega

theorem finite_scope_write {base : Addr} {s : CPU} (h : CallerMemory s)
    (w : Width) (off : Nat) (lim : off + w.bytes ≤ 208) :
    ∀ j < w.bytes, (finiteScope base s).exclusive
      ((finiteReady base s).reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  intro j hj
  have mem := caller_memory_view base h
  have region := finite_stack_region mem off w.bytes (by omega)
  let p := (finiteReady base s).reg 2#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 j
  have localHit := Crypto.ARM64.Imported.caller_region_contains_offset _ region.1 j hj
  have broad := finite_stack_region mem 0 208 (by decide)
  have broadHit := Crypto.ARM64.Imported.caller_region_contains_offset _ broad.1 (off + j) (by change off + j < 208; omega)
  simp only [BitVec.add_zero, BitVec.ofNat_add, ← BitVec.add_assoc] at broadHit
  apply Or.inl
  refine ⟨region.2 p localHit, ?_⟩
  apply finite_work_below_saved h (u := finiteReady base s)
    (finite_entry_state (proofView base s)).1 0 208 (by decide) (by decide) p
  simpa only [BitVec.sub_zero, Nat.zero_add] using broadHit

theorem finite_view_stack_read {base : Addr} {s : CPU} (h : CallerMemory s) (w : Width) (off : Nat)
    (fits : off + w.bytes ≤ 320) (aligned : off % w.bytes = 0) :
    (Access.read ((finiteView base s).reg 2#5 + BitVec.ofNat 64 off) w).permitted (finiteView base s).mem = true := by
  let r := finiteReady base s
  have mem := caller_memory_view base h
  have region := finite_stack_region mem off w.bytes fits
  have holds : ∀ j < w.bytes, (finiteScope base s).protected
      ((r.reg 2#5 + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
    intro j hj
    apply (finite_scope_protected h _).mpr
    exact Or.inr (Or.inl (region.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ region.1 j hj)))
  simp only [Access.permitted, Crypto.BlsFp6Mul.RISCV64.view_register]
  rw [view_mem, restricted_read holds]
  exact finite_stack_read mem w off fits aligned

theorem finite_view_stack_write {base : Addr} {s : CPU} (h : CallerMemory s) (w : Width) (off : Nat)
    (fits : off + w.bytes ≤ 208) (aligned : off % w.bytes = 0) :
    (Access.write ((finiteView base s).reg 2#5 + BitVec.ofNat 64 off) w).permitted (finiteView base s).mem = true := by
  have mem := caller_memory_view base h
  simp only [Access.permitted, Crypto.BlsFp6Mul.RISCV64.view_register]
  rw [view_mem, restricted_write (finite_scope_write (base := base) h w off fits)]
  exact finite_stack_write mem w off (by omega) aligned

theorem finite_view_region {base : Addr} {s : CPU} (h : CallerMemory s) (off n : Nat)
    (lim : off + n ≤ 320) :
    let r : Region := ⟨(finiteView base s).reg 2#5 + BitVec.ofNat 64 off, n⟩
    r.Valid ∧ ∀ p, r.Contains p → (callerStack s).Contains p := by
  have start : (finiteView base s).reg 2#5 = (finiteReady base s).reg 2#5 :=
    Crypto.BlsFp6Mul.RISCV64.view_register _ _ _
  have geom := finite_stack_region (caller_memory_view base h) off n lim
  dsimp only at geom ⊢
  simp only [start]
  exact geom

end Crypto.BlsG1Uncompress.RISCV64
