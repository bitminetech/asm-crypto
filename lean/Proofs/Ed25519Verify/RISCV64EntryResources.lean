import Proofs.Ed25519Verify.RISCV64EntryInput

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained Environment Run)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside EncodedByteList)

theorem EntryInput.workContained {base scope root text} (q : EntryInput base scope root text) :
    Contained (workScope root scope) scope := by
  have x := Crypto.Ed25519.Verify.RISCV64.workContained q.key.caller
  have y := proofContained q.key.caller q.key.flag
  exact ⟨fun p h => y.1 p (x.1 p h), fun p h => y.2 p (x.2 p h)⟩

theorem EntryInput.workReadonly {base scope root text} (q : EntryInput base scope root text)
    {r : Region} (stack : (rootFrame root).Disjoint r) (flag : (flagArea root).Disjoint r) :
    ∀ p, r.Contains p → ¬(workScope root scope).exclusive p := by
  intro p h writes
  apply (show ¬(proofScope root scope).exclusive p from
    fun hit => hit.elim (fun h' => stack p ⟨h', h⟩) (fun h' => flag p ⟨h', h⟩))
  exact (Crypto.Ed25519.Verify.RISCV64.workContained q.key.caller).2 p writes

theorem EntryInput.holdsWork {base scope root text} (q : EntryInput base scope root text) :
    ∀ p, (rootFrame root).Contains p → (workScope root scope).protected p :=
  fun p h => .inl (q.key.caller.holdsFrame p h)

theorem EntryInput.holdsText {base scope root text} (q : EntryInput base scope root text) :
    ∀ p, text.Contains p → (workScope root scope).protected p :=
  fun p h => .inl (q.key.caller.holds p h)

theorem EntryInput.readCode {base scope root text} (q : EntryInput base scope root text) :
    ∀ p, text.Contains p → ¬(workScope root scope).exclusive p :=
  fun p h => q.key.codeReadonly p h ∘ (Crypto.Ed25519.Verify.RISCV64.workContained q.key.caller).2 p

theorem EntryInput.codeAt {base scope root text} (q : EntryInput base scope root text)
    {address bytes image} (t : CallerText image address bytes root)
    (inside : ∀ p, (⟨address, bytes⟩ : Region).Contains p → text.Contains p)
    {env tick m events next s} (run : Progress (workScope root scope) env tick m root events next s) :
    CallerText image address bytes s := by
  have h (i : Nat) (fit : i < bytes) :=
    inside _ (caller_region_contains_offset ⟨address, bytes⟩ t.ram.noWrap i fit)
  exact text_after run t (fun i fit => q.holdsText _ (h i fit)) (fun i fit => q.readCode _ (h i fit))

theorem ReadArea.work {scope root r} (a : ReadArea scope root r) : ReadArea (workScope root scope) root r :=
  ⟨a.ram, fun p h => .inl (a.holds p h), a.read⟩

theorem ReadArea.keepsWord {scope root r} (a : ReadArea scope root r)
    {env tick m events next s} (run : Progress scope env tick m root events next s)
    (fixed : ∀ p, r.Contains p → ¬scope.exclusive p) (off : Nat) (fit : off + 8 ≤ r.bytes) :
    s.mem.read64 (r.base + BitVec.ofNat 64 off) = root.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact a.kept run fixed _ (caller_region_contains_offset _ a.ram.noWrap _ (by have := i.isLt; omega))

set_option maxHeartbeats 1000000 in
theorem ReadArea.keepsField {scope root r} (a : ReadArea scope root r)
    {env tick m events next s} (run : Progress scope env tick m root events next s)
    (fixed : ∀ p, r.Contains p → ¬scope.exclusive p) (off : Nat) (fit : off + 32 ≤ r.bytes) :
    Crypto.Ed25519.FePow.RISCV64.fieldAt s (r.base + BitVec.ofNat 64 off) =
      Crypto.Ed25519.FePow.RISCV64.fieldAt root (r.base + BitVec.ofNat 64 off) := by
  have valid := a.ram.offset fit (by decide : 0 < 32)
  apply Crypto.Ed25519.PointEncode.RISCV64.heldField (region := regionSlice r off 32) valid.noWrap rfl
  intro p hp
  exact a.kept run fixed p (regionSlice_inside r off 32 a.ram.noWrap fit p hp)

theorem WriteArea.advance {scope : BorrowScope} {root s : CPU} {r : Region}
    (a : WriteArea scope root r) {env tick m events next} (run : Progress scope env tick m root events next s) :
    WriteArea scope s r := by
  refine ⟨a.ram, a.owns, ?_⟩
  intro p hit
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  have eq : i = 0 := by omega
  subst i
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, run.ran.keepsPermissions (.inr (a.owns p hit))]
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    (allPerm_true_iff _ _ _ _).mp (a.write p hit) 0 (by decide)

theorem RootStack.readSlice {root s scope} (stack : RootStack root s)
    (has : ∀ p, (rootFrame root).Contains p → scope.protected p)
    (off len : Nat) (fit : off + len ≤ 2000) (positive : 0 < len) :
    ReadArea scope s (regionSlice (rootFrame root) off len) :=
  ⟨stack.ram.offset fit positive,
    fun p h => has p (regionSlice_inside _ _ _ stack.ram.noWrap fit p h),
    fun p h => stack.readable p (regionSlice_inside _ _ _ stack.ram.noWrap fit p h)⟩

theorem RootStack.writeSlice {root s scope} (stack : RootStack root s)
    (has : ∀ p, (workArea root).Contains p → scope.exclusive p)
    (off len : Nat) (fit : off + len ≤ 1888) (positive : 0 < len) :
    WriteArea scope s (regionSlice (rootFrame root) off len) := by
  have valid : (workArea root).Valid := by
    change ((rootFrame root).base + 0#64).toNat + 1888 ≤ 2^64
    simpa only [BitVec.add_zero] using
      (stack.ram.offset (by decide : 0 + 1888 ≤ 2000) (by decide)).noWrap
  have inside (p : Addr) (h : (regionSlice (rootFrame root) off len).Contains p) :
      (workArea root).Contains p := by
    apply regionSlice_inside (workArea root) off len valid fit p
    simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have cap : off + len ≤ 2000 := by omega
  exact ⟨stack.ram.offset cap positive, fun p h => has p (inside p h),
    fun p h => stack.writable _ (regionSlice_inside _ off len stack.ram.noWrap cap p h)⟩

end Crypto.Ed25519.Verify.RISCV64
