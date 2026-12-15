import Proofs.BlsFinalExponentiation.Stages

namespace Crypto.BlsFinalExponentiation

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word slice slice_valid slice_inside)
open Crypto.BlsFp12Mul (whole element values isCanonical)

/-- Accessible extents are independent of the size reported by the header. -/
structure Buffers where
  src : Word
  dst : Word
  work : Region

def Buffers.header (b : Buffers) : Region := ⟨b.work.base, 8⟩

def Buffers.layout (b : Buffers) (table : Word) (child : Region) : Layout :=
  ⟨b.src, b.dst, b.work.base + 8#64, table, child⟩

structure Buffers.Valid (b : Buffers) : Prop where
  source : (whole b.src).Valid
  destination : (whole b.dst).Valid
  scratch : b.work.Valid
  header : 8 ≤ b.work.bytes
  representable : b.work.bytes < 2^64
  srcAligned : b.src.toNat % 8 = 0
  dstAligned : b.dst.toNat % 8 = 0
  workAligned : b.work.base.toNat % 8 = 0
  separate : (whole b.dst).Disjoint (whole b.src)
  workInput : b.work.Disjoint (whole b.src)
  workResult : b.work.Disjoint (whole b.dst)

def needed : Nat := 8 + 5 * 576

def status (bytes : Nat) : Word := if needed ≤ bytes then 0#64 else 1#64

def Outcome (b : Buffers) (m n : Arm64.Memory) (ret : Word) : Prop :=
  ret = status b.work.bytes ∧
  (needed ≤ b.work.bytes → values n b.dst = reference (element m b.src)) ∧
  (b.work.bytes < needed → ∀ p, (whole b.dst).Contains p ∨ b.work.Contains p →
    n.cells p = m.cells p)

theorem status_short_iff (n : Nat) : status n = 1#64 ↔ n < 2888 := by
  simp [status, needed]

theorem status_ok_iff (n : Nat) : status n = 0#64 ↔ 2888 ≤ n := by
  simp [status, needed]

theorem Buffers.header_inside {b : Buffers} (v : b.Valid) (p : Word)
    (hit : b.header.Contains p) : b.work.Contains p :=
  ⟨hit.1,lt_of_lt_of_le hit.2 (Nat.add_le_add_left v.header _)⟩

theorem Buffers.enough {b : Buffers} (v : b.Valid) {m : Arm64.Memory}
    (read : m.read64 b.work.base = BitVec.ofNat 64 b.work.bytes) :
    2888#64 ≤ m.read64 b.work.base ↔ needed ≤ b.work.bytes := by
  rw [read, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.representable]
  rfl

theorem Buffers.work_inside {b : Buffers} (v : b.Valid) (fit : needed ≤ b.work.bytes)
    (table : Word) (child : Region) (p : Word) :
    (b.layout table child).scratch.Contains p → b.work.Contains p :=
  slice_inside b.work 8 2880 v.scratch fit (by decide) p

theorem Buffers.toLayout {b : Buffers} (v : b.Valid) (fit : needed ≤ b.work.bytes)
    {table : Word} {child : Region} (tab : (Region.mk table 24).Valid)
    (src : child.Disjoint (whole b.src)) (dst : child.Disjoint (whole b.dst))
    (stk : child.Disjoint b.work) : (b.layout table child).Valid :=
  ⟨v.source,v.destination,slice_valid b.work 8 2880 v.scratch fit (by decide),tab,v.separate,
    fun p h => v.workInput p ⟨work_inside v fit table child p h.1,h.2⟩,
    fun p h => v.workResult p ⟨work_inside v fit table child p h.1,h.2⟩,src,dst,
    fun p h => stk p ⟨h.1,work_inside v fit table child p h.2⟩⟩

theorem Buffers.slot_aligned {b : Buffers} (v : b.Valid) (_fit : needed ≤ b.work.bytes)
    (table : Word) (child : Region) (i : Slot) :
    (i.address (b.layout table child)).toNat % 8 = 0 := by
  have h := v.workAligned
  have bound : b.work.base.toNat + b.work.bytes ≤ 2^64 := v.scratch
  have hs := v.srcAligned
  have hd := v.dstAligned
  unfold needed at _fit
  cases i <;>
    simp [Slot.address, layout, Argument.address, Argument.base, Argument.offset,
      BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem Slot.writable {b : Buffers} (v : b.Valid) (fit : needed ≤ b.work.bytes)
    {table : Word} {child : Region} (hl : (b.layout table child).Valid)
    {i : Slot} (mutable : i ≠ .input) (p : Word) (hit : (i.region (b.layout table child)).Contains p) :
    (whole b.dst).Contains p ∨ b.work.Contains p := by
  by_cases out : i = .result
  · subst i
    left
    simpa only [region, output_address, Buffers.layout] using hit
  right
  exact Buffers.work_inside v fit table child p (inside hl mutable out p hit)

end Crypto.BlsFinalExponentiation
