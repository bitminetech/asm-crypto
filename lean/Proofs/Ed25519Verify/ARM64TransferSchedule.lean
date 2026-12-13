import Proofs.Ed25519Verify.ARM64RootData
import Proofs.Ed25519Verify.ARM64LinearReplay

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_word)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.BlsFp12Mul.ARM64 (view code_view)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay localInstruction NativeABIFields)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open private replayLocal replayEvents from Proofs.Ed25519Verify.ARM64RootEntry
open private decodedPlatform from Proofs.Ed25519Sign.ARM64SavedArgs
open private verifyText_size from Proofs.Ed25519Verify.ARM64Prelude

def transferTrace (pc sp src dst : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, src, 8⟩, ⟨false, src + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, src + 16#64, 8⟩, ⟨false, src + 24#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨true, dst + 16#64, 8⟩, ⟨true, dst + 24#64, 8⟩]⟩]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 5500000 in
private theorem transferObservation (f : FieldTransfer) (s : State)
    (grants : FieldCopyAccess s (s.readReg64 f.srcReg) (s.sp + f.offset)) :
    decodedEvents f.code s = transferTrace s.pc s.sp (s.readReg64 f.srcReg) (s.sp + f.offset) ∧
      (runDecoded f.code s).readReg64 .x19 = s.readReg64 .x19 ∧
      (runDecoded f.code s).readReg64 .x20 = s.readReg64 .x20 ∧
      (runDecoded f.code s).readReg64 .x21 = s.readReg64 .x21 ∧
      (runDecoded f.code s).readReg64 .x22 = s.readReg64 .x22 := by
  have r0 := grants.source 0
  have r1 := grants.source 1
  have r2 := grants.source 2
  have r3 := grants.source 3
  have w0 := grants.destination 0
  have w1 := grants.destination 1
  have w2 := grants.destination 2
  have w3 := grants.destination 3
  have align := grants.aligned
  unfold State.spAligned at align
  cases f <;>
    simp (config := {decide := true}) [FieldTransfer.srcReg, FieldTransfer.offset,
      State.readReg64, State.readReg, RegFile.read, BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  all_goals
    simp (config := {decide := true}) [FieldTransfer.code, FieldTransfer.offset, FieldTransfer.srcReg,
      copyField, transferTrace, decodedEvents, instructionObservation, dataAccesses,
      runDecoded, execInstWithSvc, execLdp, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, State.readReg64, State.writeReg, State.writeReg64, State.readReg, RegFile.read, RegFile.write,
      State.advancePC, State.setMem, Memory.readSized, Memory.writeSized,
      r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc, State.spAligned, align]

private def copyScope (base src dst : BitVec 64) : BorrowScope :=
  ⟨fun p => (verifyText base).Contains p ∨ (⟨src, 32⟩ : Region).Contains p, (⟨dst, 32⟩ : Region).Contains⟩

private theorem copiedField {s out : State} {src dst : BitVec 64} (effect : FieldCopyEffect s out src dst) :
    fieldAt out dst = fieldAt s src := by
  have word (j : Fin 4) : out.mem.read64 (dst + BitVec.ofNat 64 (8 * j.val)) =
    s.mem.read64 (src + BitVec.ofNat 64 (8 * j.val)) := by
    rw [effect.mem]
    exact writeWords_word _ _ _ 4 j.val j.isLt (by decide)
  have a := word 0
  have b := word 1
  have c := word 2
  have d := word 3
  change (⟨out.mem.read64 dst, out.mem.read64 (dst + 8#64), out.mem.read64 (dst + 16#64),
    out.mem.read64 (dst + 24#64)⟩ : Crypto.X25519.Add.Words).bytes =
    (⟨s.mem.read64 src, s.mem.read64 (src + 8#64), s.mem.read64 (src + 16#64),
      s.mem.read64 (src + 24#64)⟩ : Crypto.X25519.Add.Words).bytes
  simp only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] at a
  change out.mem.read64 (dst + 8#64) = s.mem.read64 (src + 8#64) at b
  change out.mem.read64 (dst + 16#64) = s.mem.read64 (src + 16#64) at c
  change out.mem.read64 (dst + 24#64) = s.mem.read64 (src + 24#64) at d
  rw [a, b, c, d]

set_option maxRecDepth 13000 in
theorem transfer_scheduled {base scope original s text} (f : FieldTransfer)
    (cur : RootCursor base scope original s f.site) (q : PreludeInput base scope original text)
    (srcValid : (⟨s.readReg64 f.srcReg, 32⟩ : Region).Valid)
    (srcOwned : ∀ p, (⟨s.readReg64 f.srcReg, 32⟩ : Region).Contains p → scope.protected p)
    (srcRead : ∀ p, (⟨s.readReg64 f.srcReg, 32⟩ : Region).Contains p → s.mem.canRead p 1 = true)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    let dst := s.sp + f.offset
    ∃ out, Schedule env tick ⟨s, fpcr⟩ (transferTrace s.pc s.sp (s.readReg64 f.srcReg) dst) ⟨out, fpcr⟩ ∧
      RootCursor base scope original out (f.site + 16) ∧
      fieldAt out dst = fieldAt s (s.readReg64 f.srcReg) ∧
      (∀ p, scope.protected p → ¬(⟨dst, 32⟩ : Region).Contains p → out.mem.cells p = s.mem.cells p) := by
  let dst := s.sp + f.offset
  let src := s.readReg64 f.srcReg
  let child := copyScope base src dst
  let clipped := view child s
  let offset := f.offset.toNat
  have dstSlice : Crypto.HMACSHA256.regionSlice (localFrame original.sp) (1216 + offset) 32 = ⟨dst, 32⟩ := by
    rw [rootSlice cur.sp offset 32]
    have amount : BitVec.ofNat 64 offset = f.offset := by cases f <;> rfl
    simp only [slot, amount, dst]
  have dstFit : 1216 + offset + 32 ≤ 1824 := by cases f <;> decide
  have stack := cur.stack.slice (1216 + offset) 32 (by omega)
  have valid : (⟨dst, 32⟩ : Region).Valid := dstSlice ▸ stack.1
  have write : ∀ p, (⟨dst, 32⟩ : Region).Contains p → s.mem.canWrite p 1 = true := dstSlice ▸ stack.2.2.2
  have dstOwn (p : BitVec 64) (h : (⟨dst, 32⟩ : Region).Contains p) : scope.exclusive p :=
    q.privateStack p (stack.2.1 p (dstSlice ▸ h))
  have grants : FieldCopyAccess clipped src dst := by
    refine ⟨?_, ?_, ?_⟩
    · change (s.sp &&& 15#64 == 0#64) = true
      rw [cur.sp]
      exact beq_iff_eq.mpr (Crypto.Ed25519.PublicKey.ARM64.subAligned original.sp 704
        (by have := cur.stack.space; omega) (by decide) cur.stack.aligned)
    · intro i
      exact view_region_read (scope := child) (s := s) (r := ⟨src, 32⟩) srcValid (fun p hit => .inl (.inr hit)) srcRead _ _
        (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
    · intro i
      exact view_region_write (scope := child) (s := s) (r := ⟨dst, 32⟩) valid (fun _ hit => hit) write _ _
        (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  have code : (program base).CodeLoaded clipped.mem := by
    apply code_view (cur.code q)
    intro i fit
    rw [verifyText_size] at fit
    exact .inl (.inl (caller_region_contains_offset _ q.verifyTextValid i fit))
  let out := runDecoded f.code clipped
  have eff := fieldTransfer_effect f clipped grants
  have checked : checkStraightLine program f.site f.code = true := by cases f <;> decide +kernel
  have legal : f.code.all localInstruction = true := by cases f <;> decide +kernel
  obtain ⟨events, replay⟩ := fragment_replay (s := clipped) checked cur.pc code (eff.status.trans cur.live)
  have observe := transferObservation f clipped grants
  have traceEq : events = transferTrace s.pc s.sp src dst := (replayEvents replay).trans observe.1
  have phase : LocalStage base child s (f.site + 16) (transferTrace s.pc s.sp src dst) out := by
    refine ⟨traceEq ▸ replayLocal replay legal, ?_, eff.status.trans cur.live,
      eff.sp, observe.2, ?_⟩
    · rw [eff.pc, show clipped.pc = s.pc from rfl, cur.pc, BitVec.ofNat_add, BitVec.add_assoc]
    · have same : NativeABIFields s clipped := ⟨rfl, rfl, rfl, rfl⟩
      exact Crypto.Ed25519.PointEncode.ARM64.platformCompose same
        (decodedPlatform f.code clipped (by cases f <;> decide +kernel))
  have included (p : BitVec 64) : child.protected p → scope.protected p := by
    rintro ((textHit | sourceHit) | writeHit)
    · exact q.textOwned p (q.verifyTextContains p textHit)
    · exact srcOwned p sourceHit
    · exact .inr (dstOwn p writeHit)
  have inside (p : BitVec 64) : child.exclusive p → (workArea original.sp).Contains p := by
    intro hit
    apply Crypto.HMACSHA256.regionSlice_inside _ _ _ (cur.stack.slice 0 1824 (by decide)).1 dstFit p
    have h : (Crypto.HMACSHA256.regionSlice (localFrame original.sp) (1216 + offset) 32).Contains p :=
      dstSlice ▸ hit
    simpa [workArea, Crypto.HMACSHA256.regionSlice] using h
  obtain ⟨after, run, ready, _, data, keep⟩ := schedule_stage cur q phase included dstOwn inside env tick fpcr
  have stored : fieldAt after dst = fieldAt out dst := fieldOfBytes (fun i =>
    (data _ (.inr (dstOwn _ (caller_region_contains_offset _ valid i.val i.isLt)))).symm)
  exact ⟨after, run, ready, stored.trans ((copiedField eff).trans (view_field child s src)), keep⟩

end Crypto.Ed25519.Verify.ARM64
