import Proofs.Ed25519Verify.ARM64KeyReturn
import Proofs.Ed25519Verify.ARM64RootData
import Proofs.Ed25519Verify.ARM64LinearReplay

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.BlsFp12Mul.ARM64 (view code_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open private verifyText_size from Proofs.Ed25519Verify.ARM64Prelude

def flagArea (root : State) : Region := ⟨root.readReg64 .x3, 8⟩

structure WrittenFlag (base : BitVec 64) (scope : BorrowScope) (root out : State) (value : BitVec 64) : Prop where
  leave : ExitInput base scope root out
  abi : NativeABIFields root out
  statusZero : out.readReg64 .x0 = 0
  valueAt : out.mem.read64 (root.readReg64 .x3) = value
  kept : ∀ p, scope.protected p → ¬(localFrame root.sp).Contains p → ¬(flagArea root).Contains p →
    out.mem.cells p = root.mem.cells p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem flag_stage {base scope child root s final text offset trace value}
    (q : PreludeInput base scope root text) (cur : RootCursor base scope root s offset)
    (flag : RootWrite scope root (flagArea root)) (distinct : (flagArea root).Disjoint text)
    (native : LinkedExecution (rootImage base) (view child s) trace final)
    (included : ∀ p, child.protected p → scope.protected p)
    (childWrite : ∀ p, child.exclusive p → (flagArea root).Contains p)
    (pc : final.pc = base + 384#64) (stack : final.sp = s.sp)
    (live : final.status = .Running) (status : final.readReg64 .x0 = 0)
    (platform : NativeABIFields s final)
    (store : final.mem.read64 (root.readReg64 .x3) = value)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ out, Schedule env tick ⟨s, fpcr⟩ trace ⟨out, fpcr⟩ ∧ WrittenFlag base scope root out value := by
  obtain ⟨out, serial, schedule, _, viewEnd, cpu, cells, _, stable⟩ := schedule_narrow native included
    (fun p hit => flag.owns p (childWrite p hit)) env tick
  have outSP : out.sp = s.sp := (by simpa only [projection_sp] using (congrArg State.sp cpu).symm : out.sp = final.sp).trans stack
  have outPC : out.pc = base + 384#64 := (by simpa only [projection_pc] using (congrArg State.pc cpu).symm : out.pc = final.pc).trans pc
  have outLive : out.status = .Running :=
    (by simpa only [projection_status] using (congrArg State.status cpu).symm : out.status = final.status).trans live
  have run := schedule fpcr
  have saved := (Schedule_keepsVerifierStack run q.privateStack cur.stack).slice 1824 96 (by decide)
  have tail : savedArea root.sp = (⟨root.sp - 96#64, 96⟩ : Region) := stackRegion_slice root.sp 1920 1824 96 (by decide)
  have valid : (⟨root.sp - 96#64, 96⟩ : Region).Valid := by rw [← tail]; exact saved.1
  have savedAddr : out.sp + 608#64 = root.sp - 96#64 := by rw [outSP, cur.sp]; bv_omega
  have code : (program base).CodeLoaded out.mem := by
    apply codeLoaded_of_cells (cur.code q)
    intro i fit
    rw [verifyText_size] at fit
    have hit := q.verifyTextContains _ (caller_region_contains_offset _ q.verifyTextValid i fit)
    exact stable _ (q.textOwned _ hit) (fun h => distinct _ ⟨childWrite _ h, hit⟩)
  have heldSave (p : Address) (hit : (savedArea root.sp).Contains p) : scope.protected p :=
    .inr (q.privateStack p (saved.2.1 p hit))
  have frameProof : SavedFrame root out := by
    refine ⟨outSP.trans cur.sp, ?_, ?_, ?_⟩
    · change ((out.sp + 608#64) &&& 15#64 == 0#64) = true
      rw [savedAddr]
      exact beq_iff_eq.mpr (Crypto.Ed25519.PublicKey.ARM64.subAligned root.sp 96
        (by have := cur.stack.space; omega) (by decide) cur.stack.aligned)
    · intro i
      change out.mem.canRead (out.sp + 608#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [savedAddr]
      have readable : ∀ p, (savedArea root.sp).Contains p → out.mem.canRead p 1 = true := saved.2.2.1
      exact caller_region_read _ (⟨root.sp - 96#64, 96⟩ : Region) valid (tail ▸ readable) (8 * i.val) 8
        (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
    · intro i
      change out.mem.read64 (out.sp + 608#64 + BitVec.ofNat 64 (8 * i.val)) = _
      rw [savedAddr]
      refine (read64_eq_of_cells _ ?_).trans (cur.saved i)
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hit : (savedArea root.sp).Contains (root.sp - 96#64 + BitVec.ofNat 64 (8 * i.val + j.val)) := by
        rw [tail]
        exact caller_region_contains_offset _ valid _
          (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega)
      exact stable _ (heldSave _ hit) (fun writes => flag.outside _ ⟨saved.2.1 _ hit, childWrite _ writes⟩)
  have result : out.mem.read64 (root.readReg64 .x3) = value := by
    refine (read64_eq_of_cells (n := serial.mem) _ ?_).trans ?_
    · intro i
      have hit := caller_region_contains_offset (flagArea root) flag.valid i.val i.isLt
      exact (cells _ (.inr (flag.owns _ hit))).symm
    · have bytes : final.mem.read64 (root.readReg64 .x3) = serial.mem.read64 (root.readReg64 .x3) := by
        rw [viewEnd]
        exact restricted_read64 child serial.mem _
      exact bytes.symm.trans store
  have statusOut : out.readReg64 .x0 = 0 :=
    (projection_read64 out .x0).symm.trans ((congrArg (fun st : State => st.readReg64 .x0) cpu).symm.trans
      ((projection_read64 final .x0).trans status))
  have prev : NativeABIFields root s := ⟨cur.platform, cur.vectors, cur.fpsr, cur.tls⟩
  have plat := Crypto.Ed25519.PointEncode.ARM64.platformCompose
    (Crypto.Ed25519.PointEncode.ARM64.platformCompose prev platform)
    (Crypto.Ed25519.Sign.ARM64.Expander.platformFromProjection cpu.symm)
  exact ⟨out, run, ⟨⟨outPC, outLive, code, fun p h => q.textOwned p (q.verifyTextContains p h),
    q.verifyTextValid, heldSave, saved.1, frameProof⟩, plat, statusOut, result,
    fun p held outside noFlag => (stable p held (fun hp => noFlag (childWrite p hp))).trans
      (cur.externalCells p held outside)⟩⟩

theorem WrittenFlag.complete {base scope root before value}
    (step : WrittenFlag base scope root before value)
    (flag : RootWrite scope root (flagArea root))
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ out, Schedule env tick ⟨before, fpcr⟩
      (restoreTrace before.pc before.sp (root.readReg64 .lr)) ⟨out, fpcr⟩ ∧
      Returned root out 0 ∧ out.mem.read64 (root.readReg64 .x3) = value ∧
      (∀ p, scope.protected p → ¬(localFrame root.sp).Contains p → ¬(flagArea root).Contains p →
        out.mem.cells p = root.mem.cells p) := by
  obtain ⟨out, run, sp, pc, saves, x18, vec, fpsr, tls, result, live, still⟩ :=
    exit_scheduled step.leave env tick
  refine ⟨out, run fpcr, ⟨sp, pc, saves, x18.trans step.abi.platform, vec.trans step.abi.vectors,
    fpsr.trans step.abi.fpsr, tls.trans step.abi.tls, result.trans step.statusZero, live⟩, ?_,
    fun p held stack outFlag => (still p held).trans (step.kept p held stack outFlag)⟩
  refine (read64_eq_of_cells _ ?_).trans step.valueAt
  intro i
  have hit := caller_region_contains_offset (flagArea root) flag.valid i.val i.isLt
  exact still _ (.inr (flag.owns _ hit))

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (fragment_replay)
open private decodedPlatform from Proofs.Ed25519Sign.ARM64SavedArgs
open private replayLocal replayEvents from Proofs.Ed25519Verify.ARM64RootEntry
open private setFlag zeroStatus from Proofs.Ed25519Verify.ARM64Compare

def scalarRejectTrace (base sp flag : BitVec 64) : List InstructionObservation :=
  [⟨base + 376#64, base + 380#64, sp, sp, [⟨true, flag, 8⟩]⟩,
   ⟨base + 380#64, base + 384#64, sp, sp, []⟩]

private def rejectionBorrow (base : BitVec 64) (root : State) : BorrowScope :=
  ⟨(verifyText base).Contains, (flagArea root).Contains⟩

private theorem rejectTrace_of_grant {base : BitVec 64} {s : State}
    (pc : s.pc = base + 376#64) (grant : s.mem.canWrite (s.readReg64 .x22) 8 = true) :
    decodedEvents scalarReject s = scalarRejectTrace base s.sp (s.readReg64 .x22) := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at grant
  simp (config := {decide := true}) [scalarReject, scalarRejectTrace, setFlag, zeroStatus,
    decodedEvents, instructionObservation, dataAccesses, execInstWithSvc, execStr, execMoveWide,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.setMem,
    State.readReg64, State.readReg, RegFile.read, State.writeReg64, State.writeReg,
    State.advancePC, RegFile.write, grant, pc, BitVec.add_assoc]

set_option maxRecDepth 12000 in
theorem scalarReject_scheduled {base scope root s text}
    (q : PreludeInput base scope root text) (cur : RootCursor base scope root s 376)
    (flag : RootWrite scope root (flagArea root)) (distinct : (flagArea root).Disjoint text)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ out, Schedule env tick ⟨s, fpcr⟩ (scalarRejectTrace base s.sp (root.readReg64 .x3)) ⟨out, fpcr⟩ ∧
      WrittenFlag base scope root out 0 := by
  let child := rejectionBorrow base root
  let clipped := view child s
  have reg : clipped.readReg64 .x22 = root.readReg64 .x3 := cur.registers.2.2.2
  have grant : clipped.mem.canWrite (clipped.readReg64 .x22) 8 = true := by
    rw [reg]
    have allowed := view_region_write (scope := child) (s := s) flag.valid (fun _ h => h)
      (flag.current cur) 0 8 (by change 0 + 8 ≤ 8; decide)
    simpa [flagArea] using allowed
  have code : (program base).CodeLoaded clipped.mem := by
    apply code_view (cur.code q)
    intro i fit
    rw [verifyText_size] at fit
    exact .inl (caller_region_contains_offset _ q.verifyTextValid i fit)
  let final := runDecoded scalarReject clipped
  have effect := scalarReject_effect clipped grant
  obtain ⟨ev, native⟩ := fragment_replay (s := clipped) compare_decodes.2.2 cur.pc code
    (effect.status.trans cur.live)
  have trace : ev = scalarRejectTrace base s.sp (root.readReg64 .x3) :=
    (replayEvents native).trans ((rejectTrace_of_grant (s := clipped) cur.pc grant).trans
      (congrArg (scalarRejectTrace base s.sp) reg))
  have path : LinkedExecution (rootImage base) clipped (scalarRejectTrace base s.sp (root.readReg64 .x3)) final :=
    trace ▸ replayLocal native (by decide +kernel)
  have includes (p : Address) : child.protected p → scope.protected p := by
    rintro (textHit | flagHit)
    · exact q.textOwned p (q.verifyTextContains p textHit)
    · exact .inr (flag.owns p flagHit)
  have next : final.pc = base + 384#64 := by
    rw [effect.pc, show clipped.pc = s.pc from rfl, cur.pc, BitVec.add_assoc]
    rfl
  have platform : NativeABIFields s final := by
    have same : NativeABIFields s clipped := ⟨rfl, rfl, rfl, rfl⟩
    exact Crypto.Ed25519.PointEncode.ARM64.platformCompose same
      (decodedPlatform scalarReject clipped (by decide +kernel))
  have written : final.mem.read64 (root.readReg64 .x3) = 0#64 := by
    rw [effect.mem, reg]
    have write := writeWords_word clipped.mem (root.readReg64 .x3) (fun _ => 0) 1 0 (by decide) (by decide)
    simpa [Crypto.HMACSHA256.ARM64.writeWords] using write
  exact flag_stage q cur flag distinct path includes (fun _ h => h) next effect.sp
    (effect.status.trans cur.live) effect.code platform written env tick fpcr

end Crypto.Ed25519.Verify.ARM64
