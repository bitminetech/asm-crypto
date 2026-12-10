import Proofs.BlsFpPow.ARMStandardAuthority

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.BlsFpPow.ARM64 (fullStack localBase savedArea)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.FrInverse.ARM64 (subregion subregion_valid subregion_member subregions_disjoint)

abbrev Slot := Fin 17

def slot (s : State) (i : Slot) : Region := subregion (fullStack s) (32 + 48 * i.val) 48

theorem slot_valid {base : Word} (c : Invocation base) (i : Slot) : (slot c.cpu i).Valid :=
  subregion_valid c.validStack (by change 32 + 48 * i.val + 48 ≤ 944; have := i.isLt; omega)

theorem slot_in_stack {base : Word} (c : Invocation base) (i : Slot) {p : Word}
    (here : (slot c.cpu i).Contains p) : (fullStack c.cpu).Contains p :=
  subregion_member c.validStack (by change 32 + 48 * i.val + 48 ≤ 944; have := i.isLt; omega) here

theorem slot_base (s : State) (i : Slot) : (slot s i).base = localBase s + BitVec.ofNat 64 (48 * i.val) := by
  change s.sp - 944#64 + BitVec.ofNat 64 (32 + 48 * i.val) = s.sp - 912#64 + _
  rw [BitVec.ofNat_add]
  bv_omega

theorem callee_top (s : State) : (calleeArea s).base = localBase s - 32#64 := by
  change s.sp - 944#64 + 0#64 = s.sp - 912#64 - 32#64
  bv_omega

theorem callee_slot {base : Word} (c : Invocation base) (i : Slot) :
    (calleeArea c.cpu).Disjoint (slot c.cpu i) :=
  subregions_disjoint c.validStack (by change 32 + 48 * i.val + 48 ≤ 944; have := i.isLt; omega)
    (by omega)

theorem slot_separated {base : Word} (c : Invocation base) {i j : Slot} (order : i.val < j.val) :
    (slot c.cpu i).Disjoint (slot c.cpu j) :=
  subregions_disjoint c.validStack (by change 32 + 48 * j.val + 48 ≤ 944; have := j.isLt; omega)
    (by omega)

theorem stack_pool {base : Word} (c : Invocation base) :
    (fullStack c.cpu).Disjoint (poolArea base) := fun a h =>
  c.constantsDisjoint a (.inr h.1) (.inr h.2)

theorem stack_product {base : Word} (c : Invocation base) :
    (fullStack c.cpu).Disjoint (productArea base) := fun a h =>
  c.codeDisjoint a (.inr h.1) (.inr h.2)

theorem slot_saved {base : Word} (c : Invocation base) (i : Slot) :
    (slot c.cpu i).Disjoint (savedArea c.cpu) :=
  subregions_disjoint c.validStack (by change 848 + 96 ≤ 944; decide)
    (by change 32 + 48 * i.val + 48 ≤ 848; have := i.isLt; omega)

theorem child_saved {base : Word} (c : Invocation base) :
    (calleeArea c.cpu).Disjoint (savedArea c.cpu) :=
  subregions_disjoint c.validStack (by change 848 + 96 ≤ 944; decide) (by decide)

structure WorkingMemory {base : Word} (c : Invocation base) (s : State) : Prop where
  stack : s.sp = localBase c.cpu
  sameOutsideStack : ∀ a, ¬(fullStack c.cpu).Contains a → s.mem.cells a = c.cpu.mem.cells a
  readable : ∀ a n, c.cpu.mem.canRead a n = true → s.mem.canRead a n = true
  writable : ∀ a n, s.mem.canWrite a n = c.cpu.mem.canWrite a n
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p

namespace WorkingMemory
variable {base : Word} {c : Invocation base} {s : State} (w : WorkingMemory c s)
include w

theorem stackRead (r : Region) (valid : r.Valid) (inStack : ∀ p, r.Contains p → (fullStack c.cpu).Contains p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) : s.mem.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
  w.readable _ _ (caller_region_read _ r valid (fun p here => c.stackRead _ (inStack _ here)) _ _ fits)

theorem stackWrite (r : Region) (valid : r.Valid) (inStack : ∀ p, r.Contains p → (fullStack c.cpu).Contains p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) : s.mem.canWrite (r.base + BitVec.ofNat 64 off) 8 = true := by
  rw [w.writable]
  exact caller_region_write _ r valid (fun p here => c.stackWrite _ (inStack _ here)) _ _ fits

end WorkingMemory
end Crypto.BlsFpPow.ARM64.Standard
