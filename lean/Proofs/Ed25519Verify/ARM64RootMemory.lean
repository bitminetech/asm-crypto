import Proofs.Ed25519Verify.ARM64LinearReplay
import Proofs.Ed25519PointDecode.ARM64Scheduled

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_valid stackRegion_slice readGrant_slice writeGrant_slice)

def slot (s : State) (offset width : Nat) : Region :=
  ⟨s.sp + BitVec.ofNat 64 offset, width⟩

theorem rootSlice {root : BitVec 64} {s : State} (depth : s.sp = root - 704#64)
    (offset width : Nat) : regionSlice (localFrame root) (1216 + offset) width = slot s offset width := by
  have origin := stackRegion_slice root 1920 1216 704 (by decide)
  have addr : (localFrame root).base + BitVec.ofNat 64 1216 = s.sp :=
    (congrArg Region.base origin).trans depth.symm
  change (⟨(localFrame root).base + BitVec.ofNat 64 (1216 + offset), width⟩ : Region) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, addr]
  rfl

set_option maxRecDepth 10000 in
theorem childSlice {root : BitVec 64} {s : State} (depth : s.sp = root - 704#64)
    {n : Nat} (below : n ≤ 1216) :
    regionSlice (localFrame root) (1216 - n) n = ⟨s.sp - BitVec.ofNat 64 n, n⟩ := by
  have atStack := congrArg Region.base (rootSlice (s := s) depth 0 0)
  change (localFrame root).base + BitVec.ofNat 64 (1216 + 0) =
    s.sp + BitVec.ofNat 64 0 at atStack
  simp only [Nat.add_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at atStack
  have offset : BitVec.ofNat 64 (1216 - n) + BitVec.ofNat 64 n = 1216#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel below]
  unfold regionSlice
  congr 1
  rw [← atStack, ← offset, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem Stack.slice {root : BitVec 64} {m : Arm64.Memory} (stack : Stack root m)
    (offset width : Nat) (fit : offset + width ≤ 1920) :
    let area := regionSlice (localFrame root) offset width
    area.Valid ∧
      (∀ p, area.Contains p → (localFrame root).Contains p) ∧
      (∀ p, area.Contains p → m.canRead p 1 = true) ∧
      (∀ p, area.Contains p → m.canWrite p 1 = true) := by
  have full := stackRegion_valid root 1920 stack.space
  exact ⟨regionSlice_valid _ _ _ full fit, regionSlice_inside _ _ _ full fit,
    readGrant_slice _ _ _ _ full fit stack.readable, writeGrant_slice _ _ _ _ full fit stack.writable⟩

abbrev workArea (root : BitVec 64) : Region := regionSlice (localFrame root) 0 1824
abbrev savedArea (root : BitVec 64) : Region := regionSlice (localFrame root) 1824 96

structure RootCursor (base : BitVec 64) (scope : BorrowScope) (original state : State)
    (offset : Nat) : Prop where
  pc : state.pc = base + BitVec.ofNat 64 offset
  live : state.status = .Running
  sp : state.sp = original.sp - 704#64
  registers : state.readReg64 .x19 = original.readReg64 .x0 ∧
    state.readReg64 .x20 = original.readReg64 .x1 ∧
    state.readReg64 .x21 = original.readReg64 .x2 ∧
    state.readReg64 .x22 = original.readReg64 .x3
  platform : state.readReg64 .x18 = original.readReg64 .x18
  vectors : state.vregs = original.vregs
  fpsr : state.fpsr = original.fpsr
  tls : state.tpidrEl0 = original.tpidrEl0
  stack : Stack original.sp state.mem
  cells : ∀ p, scope.protected p → ¬(workArea original.sp).Contains p →
    ¬(savedArea original.sp).Contains p → state.mem.cells p = original.mem.cells p
  saved : ∀ i : Fin 12, state.mem.read64 (original.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    original.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)

open Crypto.Ed25519.PointDecode.ARM64 (RangeInvocation inputArea frameArea storageArea callerOutput)

set_option maxRecDepth 10000 in
theorem decoder_range {root : BitVec 64} {s : State}
    (depth : s.sp = root - 704#64) (stack : Stack root s.mem)
    (fits : (inputArea s).Valid)
    (separate : (localFrame root).Disjoint (inputArea s))
    (readable : ∀ p, (inputArea s).Contains p → s.mem.canRead p 1 = true) :
    RangeInvocation s := by
  have align := Crypto.Ed25519.PublicKey.ARM64.subAligned root 704
    (by have := stack.space; omega) (by decide) stack.aligned
  rw [← depth] at align
  have enough : 704 ≤ s.sp.toNat := by
    rw [depth, BitVec.toNat_sub_of_le (by
      change 704 ≤ root.toNat
      have := stack.space
      omega)]
    change 704 ≤ root.toNat - 704
    have := stack.space
    omega
  have frameEq : regionSlice (localFrame root) 768 448 = frameArea s :=
    childSlice depth (n := 448) (by decide)
  have saveEq : regionSlice (localFrame root) 1120 96 = (⟨s.sp - 96#64, 96⟩ : Region) :=
    childSlice depth (n := 96) (by decide)
  obtain ⟨frameValid, frameInside, _, frameWrite⟩ := stack.slice 768 448 (by decide)
  obtain ⟨saveValid, _, saveRead, saveWrite⟩ := stack.slice 1120 96 (by decide)
  rw [frameEq] at frameValid frameInside frameWrite
  rw [saveEq] at saveValid saveRead saveWrite
  refine ⟨beq_iff_eq.mpr align, Crypto.Ed25519.PublicKey.ARM64.subAligned _ 96 (by omega) (by decide) align,
    beq_iff_eq.mpr (Crypto.Ed25519.PublicKey.ARM64.subAligned _ 448 (by omega) (by decide) align),
    frameValid, fits, fun p h => separate p ⟨frameInside p h.1, h.2⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    exact caller_region_write _ _ saveValid saveWrite _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    exact caller_region_read _ _ saveValid saveRead _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    exact caller_region_read _ _ fits readable _ _ (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  · intro i
    exact caller_region_write _ _ frameValid frameWrite _ _ (by change 8 * i.val + 8 ≤ 448; have := i.isLt; omega)

end Crypto.Ed25519.Verify.ARM64
