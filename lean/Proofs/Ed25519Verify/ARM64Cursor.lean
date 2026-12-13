import Proofs.Ed25519Verify.ARM64Exit

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.HMACSHA256 (stackRegion_slice stackRegion_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open private verifyText_size from Proofs.Ed25519Verify.ARM64Prelude

theorem RootCursor.externalCells {base scope original state offset}
    (cursor : RootCursor base scope original state offset) (p : BitVec 64)
    (owned : scope.protected p) (outside : ¬(localFrame original.sp).Contains p) :
    state.mem.cells p = original.mem.cells p :=
  cursor.cells p owned
    (fun hit => outside ((cursor.stack.slice 0 1824 (by decide)).2.1 p hit))
    (fun hit => outside ((cursor.stack.slice 1824 96 (by decide)).2.1 p hit))

theorem RootCursor.code {base scope original state offset text}
    (cursor : RootCursor base scope original state offset) (q : PreludeInput base scope original text) :
    (program base).CodeLoaded state.mem := by
  apply codeLoaded_of_cells q.code
  intro i fit
  rw [verifyText_size] at fit
  have hit := q.verifyTextContains _ (caller_region_contains_offset _ q.verifyTextValid i fit)
  exact cursor.externalCells _ (q.textOwned _ hit) (fun stack => q.textApart _ ⟨stack, hit⟩)

theorem RootCursor.advance {base scope original before after offset target text}
    {env : BorrowEnvironment scope (fun _ => True)} {tick events fpcr}
    (cursor : RootCursor base scope original before offset)
    (q : PreludeInput base scope original text)
    (run : Schedule env tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩)
    (pc : after.pc = base + BitVec.ofNat 64 target)
    (live : after.status = .Running)
    (sp : after.sp = before.sp)
    (reg : after.readReg64 .x19 = before.readReg64 .x19 ∧ after.readReg64 .x20 = before.readReg64 .x20 ∧
      after.readReg64 .x21 = before.readReg64 .x21 ∧ after.readReg64 .x22 = before.readReg64 .x22)
    (platform : NativeABIFields before after)
    (keep : ∀ p, scope.protected p → ¬(workArea original.sp).Contains p → after.mem.cells p = before.mem.cells p) :
    RootCursor base scope original after target := by
  obtain ⟨a, b, c, d⟩ := reg
  obtain ⟨e, f, g, h⟩ := cursor.registers
  refine ⟨pc, live, sp.trans cursor.sp, ⟨a.trans e, b.trans f, c.trans g, d.trans h⟩,
    platform.platform.trans cursor.platform, platform.vectors.trans cursor.vectors,
    platform.fpsr.trans cursor.fpsr, platform.tls.trans cursor.tls,
    Schedule_keepsVerifierStack run q.privateStack cursor.stack,
    fun p own work save => (keep p own work).trans (cursor.cells p own work save), ?_⟩
  intro i
  refine (read64_eq_of_cells _ ?_).trans (cursor.saved i)
  intro j
  have saveQ := q.stack.slice 1824 96 (by decide)
  have savedEq : savedArea original.sp = (⟨original.sp - 96#64, 96⟩ : Region) :=
    stackRegion_slice original.sp 1920 1824 96 (by decide)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hit : (savedArea original.sp).Contains (original.sp - 96#64 + BitVec.ofNat 64 (8 * i.val + j.val)) := by
    rw [savedEq]
    exact caller_region_contains_offset _ (savedEq ▸ saveQ.1) _
      (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega)
  exact keep _ (.inr (q.privateStack _ (saveQ.2.1 _ hit))) (fun work =>
    regionSlices_disjoint (localFrame original.sp) 0 1824 1824 96
      (stackRegion_valid original.sp 1920 q.stack.space) (by decide) (by change 1824 + 96 ≤ 1920; decide) _
      ⟨work, hit⟩)

theorem RootCursor.advanceNative {base scope original before after offset target text}
    {env : BorrowEnvironment scope (fun _ => True)} {tick events fpcr}
    (cursor : RootCursor base scope original before offset)
    (q : PreludeInput base scope original text)
    (run : Schedule env tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩)
    (pc : after.pc = base + BitVec.ofNat 64 target) (live : after.status = .Running)
    (abi : ModeledCPUABI before after)
    (keep : ∀ p, scope.protected p → ¬(workArea original.sp).Contains p → after.mem.cells p = before.mem.cells p) :
    RootCursor base scope original after target := by
  have reads (i : Fin 13) := congrFun abi.nonvolatile i
  exact cursor.advance q run pc live abi.stack
    ⟨reads 1, reads 2, reads 3, reads 4⟩ ⟨reads 0, abi.vectors, abi.fpsr, abi.threadPointer⟩ keep

set_option maxRecDepth 10000 in
theorem RootCursor.exitInput {base scope original state text}
    (cursor : RootCursor base scope original state 384)
    (q : PreludeInput base scope original text) : ExitInput base scope original state := by
  have saved := cursor.stack.slice 1824 96 (by decide)
  have savedEq : savedArea original.sp = (⟨original.sp - 96#64, 96⟩ : Region) :=
    stackRegion_slice original.sp 1920 1824 96 (by decide)
  have address : state.sp + 608#64 = original.sp - 96#64 := by rw [cursor.sp]; bv_omega
  refine ⟨cursor.pc, cursor.live, cursor.code q, fun p hit => q.textOwned p (q.verifyTextContains p hit),
    q.verifyTextValid, fun p hit => .inr (q.privateStack p (saved.2.1 p hit)), saved.1,
    ⟨cursor.sp, ?_, ?_, ?_⟩⟩
  · change (state.sp + 608#64 &&& 15#64 == 0#64) = true
    rw [address]
    exact beq_iff_eq.mpr (Crypto.Ed25519.PublicKey.ARM64.subAligned original.sp 96
      (by have := cursor.stack.space; omega) (by decide) cursor.stack.aligned)
  · intro i
    change state.mem.canRead (state.sp + 608#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [address]
    have fits : (savedArea original.sp).Valid := saved.1
    have permitted : ∀ p, (savedArea original.sp).Contains p → state.mem.canRead p 1 = true := saved.2.2.1
    exact caller_region_read _ (⟨original.sp - 96#64, 96⟩ : Region) (savedEq ▸ fits) (savedEq ▸ permitted) (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    change state.mem.read64 (state.sp + 608#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [address]
    exact cursor.saved i

end Crypto.Ed25519.Verify.ARM64
