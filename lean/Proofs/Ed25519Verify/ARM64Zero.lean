import Proofs.Ed25519Verify.ARM64RootData
import Proofs.Ed25519Verify.ARM64LinearReplay

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords writeWords_word)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.BlsFp12Mul.ARM64 (view code_view)
open Crypto.Poly1305.ARM64 (fragment_replay NativeABIFields)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open private replayEvents replayLocal from Proofs.Ed25519Verify.ARM64RootEntry
open private decodedPlatform from Proofs.Ed25519Sign.ARM64SavedArgs
open private verifyText_size from Proofs.Ed25519Verify.ARM64Prelude

def zeroTrace (pc sp : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, sp + 576#64, 8⟩, ⟨true, sp + 584#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, sp + 592#64, 8⟩, ⟨true, sp + 600#64, 8⟩]⟩]

private def zeroScope (base sp : BitVec 64) : BorrowScope :=
  ⟨(verifyText base).Contains, (⟨sp + 576#64, 32⟩ : Region).Contains⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem zero_effect (s : State)
    (grant : ∀ i : Fin 4, s.mem.canWrite (s.sp + 576#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (aligned : s.spAligned = true) :
    let out := runDecoded zeroField s
    decodedEvents zeroField s = zeroTrace s.pc s.sp ∧
    out.pc = s.pc + 12#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧
    (out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22) ∧
    out.mem = writeWords s.mem (s.sp + 576#64) (fun _ => 0#64) 4 := by
  have a := grant 0
  have b := grant 1
  have c := grant 2
  have d := grant 3
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [zeroField, zeroTrace, decodedEvents, instructionObservation,
    dataAccesses, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_add, execStp,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.readReg64, State.writeReg64,
    State.readReg, State.writeReg, RegFile.read, RegFile.write, State.setMem, State.advancePC,
    Memory.writeSized, writeWords, BitVec.add_assoc] at a b c d ⊢
  simp (config := {decide := true}) [BitVec.add_assoc, a, b, c, d, aligned]

open Crypto.Ed25519.PointEncode (Encoding)
def zeroEncoding : Encoding := Vector.replicate 32 0

theorem zeroEncoding_value : EthLib.Base.ByteOrder.ofLE zeroEncoding = 0 := by decide +kernel

set_option maxRecDepth 12000 in
theorem zero_scheduled {base scope root s text}
    (q : PreludeInput base scope root text) (cur : RootCursor base scope root s 208)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ out, Schedule env tick ⟨s, fpcr⟩ (zeroTrace (base + 208#64) s.sp) ⟨out, fpcr⟩ ∧
      RootCursor base scope root out 220 ∧ fieldAt out (s.sp + 576#64) = zeroEncoding ∧
      (∀ p, scope.protected p → ¬(⟨s.sp + 576#64, 32⟩ : Region).Contains p →
        out.mem.cells p = s.mem.cells p) := by
  let child := zeroScope base s.sp
  let clipped := view child s
  let slot := (⟨s.sp + 576#64, 32⟩ : Region)
  have exactSlot : regionSlice (localFrame root.sp) 1792 32 = slot := rootSlice cur.sp 576 32
  have grants := cur.stack.slice 1792 32 (by decide)
  have valid : slot.Valid := exactSlot ▸ grants.1
  have writable : ∀ p, slot.Contains p → s.mem.canWrite p 1 = true := exactSlot ▸ grants.2.2.2
  have owned (p : Address) (hit : child.exclusive p) : scope.exclusive p :=
    q.privateStack p (grants.2.1 p (exactSlot ▸ hit))
  have inside (p : Address) (hit : child.exclusive p) : (workArea root.sp).Contains p := by
    apply regionSlice_inside _ 1792 32 (cur.stack.slice 0 1824 (by decide)).1 (by decide : 1792 + 32 ≤ 1824) p
    have yes : (regionSlice (localFrame root.sp) 1792 32).Contains p := exactSlot ▸ hit
    simpa [workArea, regionSlice] using yes
  have wide (i : Fin 4) : clipped.mem.canWrite (clipped.sp + 576#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    view_region_write (scope := child) (s := s) valid (fun _ h => h) writable _ _
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  have align : clipped.spAligned = true := by
    change (s.sp &&& 15#64 == 0#64) = true
    rw [cur.sp]
    exact beq_iff_eq.mpr (Crypto.Ed25519.PublicKey.ARM64.subAligned root.sp 704
      (by have := cur.stack.space; omega) (by decide) cur.stack.aligned)
  have code : (program base).CodeLoaded clipped.mem := by
    apply code_view (cur.code q)
    intro i fit
    rw [verifyText_size] at fit
    exact Or.inl (caller_region_contains_offset _ q.verifyTextValid i fit)
  obtain ⟨shape, pc, sp, live, regs, memory⟩ := zero_effect clipped wide align
  obtain ⟨ev, replay⟩ := fragment_replay (s := clipped) transfers_decode.2.1 cur.pc code (live.trans cur.live)
  have htrace : ev = zeroTrace (base + 208#64) s.sp :=
    (replayEvents replay).trans (by simpa only [show clipped.pc = s.pc from rfl, cur.pc] using shape)
  let output := runDecoded zeroField clipped
  have phase : LocalStage base child s 220 (zeroTrace (base + 208#64) s.sp) output := by
    refine ⟨htrace ▸ replayLocal replay (by decide +kernel), ?_, live.trans cur.live, sp, regs, ?_⟩
    · rw [pc, show clipped.pc = s.pc from rfl, cur.pc, BitVec.add_assoc]
      rfl
    · have same : NativeABIFields s clipped := ⟨rfl, rfl, rfl, rfl⟩
      exact Crypto.Ed25519.PointEncode.ARM64.platformCompose same (decodedPlatform zeroField clipped (by decide +kernel))
  have includes (p : Address) : child.protected p → scope.protected p := by
    rintro (hit | dst)
    · exact q.textOwned p (q.verifyTextContains p hit)
    · exact .inr (owned p dst)
  obtain ⟨out, run, cursor, _, bytes, keep⟩ := schedule_stage cur q phase includes owned inside env tick fpcr
  have matchField : fieldAt out slot.base = fieldAt output slot.base := fieldOfBytes (fun i =>
    (bytes _ (.inr (owned _ (caller_region_contains_offset _ valid i.val i.isLt)))).symm)
  have zeroed : fieldAt output slot.base = zeroEncoding := by
    have lane (i : Fin 4) : output.mem.read64 (slot.base + BitVec.ofNat 64 (8 * i.val)) = 0#64 := by
      rw [memory]
      exact writeWords_word _ _ _ _ i.val i.isLt (by decide)
    have low : output.mem.read64 slot.base = 0 := by simpa using lane 0
    have mid : output.mem.read64 (slot.base + 8#64) = 0 := lane 1
    have hi : output.mem.read64 (slot.base + 16#64) = 0 := lane 2
    have last : output.mem.read64 (slot.base + 24#64) = 0 := lane 3
    change (⟨output.mem.read64 slot.base, output.mem.read64 (slot.base + 8#64),
      output.mem.read64 (slot.base + 16#64), output.mem.read64 (slot.base + 24#64)⟩ : Crypto.X25519.Add.Words).bytes = _
    rw [low, mid, hi, last]
    decide +kernel
  exact ⟨out, run, cursor, matchField.trans zeroed, keep⟩

end Crypto.Ed25519.Verify.ARM64
