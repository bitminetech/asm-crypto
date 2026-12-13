import Proofs.Ed25519Verify.RISCV64CopyStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PointDecode.RISCV64 (inputArea)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem ReadArea.slice {scope : BorrowScope} {s : CPU} {r : Region} (a : ReadArea scope s r)
    (off len : Nat) (fit : off + len ≤ r.bytes) (positive : 0 < len) :
    ReadArea scope s (regionSlice r off len) :=
  ⟨a.ram.offset fit positive, fun p hp => a.holds p (regionSlice_inside r off len a.ram.noWrap fit p hp),
    fun p hp => a.read p (regionSlice_inside r off len a.ram.noWrap fit p hp)⟩

theorem WorkCursor.writeSlice {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (off len : Nat) (fit : off + len ≤ 1888) (positive : 0 < len) :
    WriteArea (workScope root scope) s (regionSlice (rootFrame root) off len) :=
  c.stack.writeSlice (scope := workScope root scope) (fun _ h => .inl h) off len fit positive

theorem WorkCursor.prefixCopy {base scope root text} {q : EntryInput base scope root text}
    {env tick m begin ev now s} (c : WorkCursor q env tick m begin ev now s)
    (block : CopyBlock) (selected : block = .r ∨ block = .a)
    (pc : s.pc = base + BitVec.ofNat 64 block.start) (board : ScalarBoard now) :
    ∃ next out,
      WorkCursor q env tick m begin (ev ++ observePolyCode block.code s) next out ∧
      out.pc = s.pc + block.width ∧ out.reg 28#5 = s.reg 28#5 ∧
      fieldAt out (block.copy.to s) = fieldAt root (block.copy.from s) ∧
      (∀ p, (workScope root scope).protected p → ¬(⟨block.copy.to s, 32⟩ : Region).Contains p →
        out.mem.cells p = s.mem.cells p) ∧
      (observePolyCode block.code s).length = 8 := by
  let off := if block.start = 152 then 480 else 512
  let src : Region := if block.start = 152 then signatureArea root else inputArea root
  let source : Region := regionSlice src 0 32
  have srcEq : (⟨block.copy.from s, 32⟩ : Region) = source := by
    rcases selected with rfl | rfl
    · simp [source, src, CopyBlock.start, CopyBlock.copy, copyR, Copy32.from, signatureArea, regionSlice, c.locals.2.2.2.1]
    · simp [source, src, CopyBlock.start, CopyBlock.copy, copyA, Copy32.from, inputArea, regionSlice, c.locals.2.1]
  have dstEq : (⟨block.copy.to s, 32⟩ : Region) = regionSlice (rootFrame root) (1280 + off) 32 := by
    rw [slotSlice c.locals.1]
    rcases selected with rfl | rfl <;> rfl
  have original : ReadArea scope root src := by
    rcases selected with rfl | rfl <;> first | exact q.signature | exact q.key.key
  have separate : (rootFrame root).Disjoint src := by
    rcases selected with rfl | rfl <;> first | exact q.signatureFrame | exact q.key.keyStack
  have unaliased : (flagArea root).Disjoint src := by
    rcases selected with rfl | rfl <;> first | exact q.signatureFlag | exact q.key.keyFlag
  have fitSrc : 0 + 32 ≤ src.bytes := by rcases selected with rfl | rfl <;> first | exact (by decide : 32 ≤ 64) | exact (by decide : 32 ≤ 32)
  have fitDst : 1280 + off + 32 ≤ 1888 := by rcases selected with rfl | rfl <;> decide +kernel
  have srcAlign : (block.copy.from s).toNat % 8 = 0 := by
    rw [show block.copy.from s = src.base from (congrArg Region.base srcEq).trans (BitVec.add_zero _)]
    rcases selected with rfl | rfl <;> first | exact q.signatureAligned | exact q.key.keyAligned
  have dstAlign : (block.copy.to s).toNat % 8 = 0 := by
    rw [show block.copy.to s = (regionSlice (rootFrame root) (1280 + off) 32).base from congrArg Region.base dstEq]
    exact (c.stack.slice (1280 + off) 32 (by change _ ≤ 2000; omega) (by decide)
      (by rcases selected with rfl | rfl <;> decide +kernel)).aligned
  have apart : (⟨block.copy.to s, 32⟩ : Region).Disjoint ⟨block.copy.from s, 32⟩ := by
    rw [srcEq, dstEq]
    exact fun p h => separate p
      ⟨regionSlice_inside _ _ _ c.stack.ram.noWrap (by change _ ≤ 2000; omega) p h.1,
       regionSlice_inside _ _ _ original.ram.noWrap fitSrc p h.2⟩
  obtain ⟨next, out, step, pc', x28, field, frame, cost⟩ :=
    c.copy block pc board (srcEq ▸ (c.read original separate unaliased).slice 0 32 fitSrc (by decide))
      (dstEq ▸ c.writeSlice (1280 + off) 32 fitDst (by decide)) srcAlign dstAlign apart
  have kept := c.keepsField original separate unaliased 0 fitSrc
  rw [← show block.copy.from s = src.base + 0#64 from congrArg Region.base srcEq] at kept
  exact ⟨next, out, step, pc', x28, field.trans kept, frame, cost⟩

end Crypto.Ed25519.Verify.RISCV64
