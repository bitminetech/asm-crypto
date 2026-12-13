import Proofs.Ed25519Verify.ARM64Cursor
import Proofs.Ed25519Verify.ARM64KeyGate

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Mul.ARM64 (view code_view)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open private branchKey statusReject jumpReturn from Proofs.Ed25519Verify.ARM64KeyGate
open private verifyText_size from Proofs.Ed25519Verify.ARM64Prelude
open private decodedPlatform from Proofs.Ed25519Sign.ARM64SavedArgs

def keyTrace (base sp : BitVec 64) (valid : Bool) : List InstructionObservation :=
  if valid then [⟨base + 60#64, base + 72#64, sp, sp, []⟩] else
    [⟨base + 60#64, base + 64#64, sp, sp, []⟩,
     ⟨base + 64#64, base + 68#64, sp, sp, []⟩,
     ⟨base + 68#64, base + 384#64, sp, sp, []⟩]

set_option maxRecDepth 14000 in
private theorem keyTrace_replay {base : BitVec 64} {s : State}
    (pc : s.pc = base + 60#64) (live : s.status = .Running)
    (code : (program base).CodeLoaded s.mem) :
    LinkedExecution (rootImage base) s (keyTrace base s.sp (s.readReg64 .x0 == 0)) (keyGate s) := by
  let t := execute branchKey s
  let u := execute statusReject t
  have select : t = if s.readReg64 .x0 == 0 then s.setPC (s.pc + 12#64) else s.advancePC := rfl
  have tLive : t.status = .Running := by rw [select]; split <;> exact live
  have tMem : t.mem = s.mem := (operation_cbz .x0 12).keepsMemory s
  have first := oneStep (off := 60) (op := branchKey) (by decide) (by decide +kernel) pc live tLive code
    (.pure (operation_cbz .x0 12))
  by_cases b : (s.readReg64 .x0 == 0) = true
  · have effect : keyGate s = t := by rw [keyGate, if_pos (beq_iff_eq.mp b)]
    have event : instructionObservation branchKey s = ⟨base + 60#64, base + 72#64, s.sp, s.sp, []⟩ := by
      change (⟨s.pc, t.pc, s.sp, t.sp, []⟩ : InstructionObservation) = _
      rw [select, if_pos b, pc, BitVec.add_assoc]; rfl
    simpa only [keyTrace, b, if_true, effect, event] using first
  · have f : (s.readReg64 .x0 == 0) = false := Bool.eq_false_of_not_eq_true b
    have tPC : t.pc = base + 64#64 := by
      rw [select, if_neg b]; change s.pc + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
    have tSP : t.sp = s.sp := by rw [select, if_neg b]; rfl
    have uLive : u.status = .Running := tLive
    have uPC : u.pc = base + 68#64 := by change t.pc + 4#64 = _; rw [tPC, BitVec.add_assoc]; rfl
    have uSP : u.sp = s.sp := tSP
    have second := oneStep (off := 64) (op := statusReject) (by decide) (by decide +kernel)
      tPC tLive uLive (tMem.symm ▸ code) (.localStep rfl)
    have third := oneStep (off := 68) (op := jumpReturn) (by decide) (by decide +kernel)
      uPC uLive uLive (second.keeps_code (tMem.symm ▸ code)) (.pure (operation_jump 316))
    have firstEvent : instructionObservation branchKey s = ⟨base + 60#64, base + 64#64, s.sp, s.sp, []⟩ := by
      change (⟨s.pc, t.pc, s.sp, t.sp, []⟩ : InstructionObservation) = _
      rw [pc, tPC, tSP]
    have secondEvent : instructionObservation statusReject t = ⟨base + 64#64, base + 68#64, s.sp, s.sp, []⟩ := by
      change (⟨t.pc, u.pc, t.sp, u.sp, []⟩ : InstructionObservation) = _
      rw [tPC, uPC, tSP, uSP]
    have thirdEvent : instructionObservation jumpReturn u = ⟨base + 68#64, base + 384#64, s.sp, s.sp, []⟩ := by
      change (⟨u.pc, u.pc + 316#64, u.sp, u.sp, []⟩ : InstructionObservation) = _
      rw [uPC, uSP, BitVec.add_assoc]
      rfl
    have effect : keyGate s = execute jumpReturn u := by
      have ne : s.readReg64 .x0 ≠ 0 := fun eq => b (beq_iff_eq.mpr eq)
      rw [keyGate, if_neg ne]
      rfl
    simpa only [keyTrace, f, Bool.false_eq_true, if_false, effect, firstEvent, secondEvent, thirdEvent,
      List.singleton_append, List.cons_append, List.nil_append] using (first.append second).append third

private theorem keyPlatform (s : State) : NativeABIFields s (keyGate s) := by
  by_cases zero : s.readReg64 .x0 = 0
  · rw [keyGate, if_pos zero]
    exact decodedPlatform [branchKey] s rfl
  · rw [keyGate, if_neg zero]
    exact decodedPlatform [branchKey, statusReject, jumpReturn] s rfl

private theorem keyRegisters (s : State) :
    (keyGate s).readReg64 .x19 = s.readReg64 .x19 ∧ (keyGate s).readReg64 .x20 = s.readReg64 .x20 ∧
    (keyGate s).readReg64 .x21 = s.readReg64 .x21 ∧ (keyGate s).readReg64 .x22 = s.readReg64 .x22 := by
  have select : execute branchKey s =
    if s.readReg64 .x0 == 0 then s.setPC (s.pc + 12#64) else s.advancePC := rfl
  by_cases zero : s.readReg64 .x0 = 0
  · rw [keyGate, if_pos zero, select, if_pos (beq_iff_eq.mpr zero)]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have b : ¬(s.readReg64 .x0 == 0) = true := fun eq => zero (beq_iff_eq.mp eq)
    rw [keyGate, if_neg zero]
    change
      (execute jumpReturn (execute statusReject (execute branchKey s))).readReg64 .x19 = _ ∧
      (execute jumpReturn (execute statusReject (execute branchKey s))).readReg64 .x20 = _ ∧
      (execute jumpReturn (execute statusReject (execute branchKey s))).readReg64 .x21 = _ ∧
      (execute jumpReturn (execute statusReject (execute branchKey s))).readReg64 .x22 = _
    rw [select, if_neg b]
    exact ⟨rfl, rfl, rfl, rfl⟩

private def keyBorrow (base : BitVec 64) : BorrowScope :=
  ⟨(verifyText base).Contains, fun _ => False⟩

set_option maxRecDepth 14000 in
theorem keyGate_scheduled {base scope original before text}
    (q : PreludeInput base scope original text)
    (cursor : RootCursor base scope original before 60)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    let valid := before.readReg64 .x0 == 0
    ∃ after, Schedule env tick ⟨before, fpcr⟩ (keyTrace base before.sp valid) ⟨after, fpcr⟩ ∧
      RootCursor base scope original after (if valid then 72 else 384) ∧
      after.readReg64 .x0 = (if valid then 0 else 5) ∧
      (∀ p, scope.protected p → after.mem.cells p = before.mem.cells p) := by
  let child := keyBorrow base
  let clipped := view child before
  have code : (program base).CodeLoaded clipped.mem := by
    apply code_view (cursor.code q)
    intro i fit
    rw [verifyText_size] at fit
    exact .inl (caller_region_contains_offset _ q.verifyTextValid i fit)
  have replay := keyTrace_replay (s := clipped) cursor.pc cursor.live code
  have included (p : BitVec 64) : child.protected p → scope.protected p := by
    rintro (hit | impossible)
    · exact q.textOwned p (q.verifyTextContains p hit)
    · exact impossible.elim
  obtain ⟨out, _, run, _, _, projected, _, _, keep⟩ :=
    schedule_narrow replay included (fun _ impossible => impossible.elim) env tick
  have equalReg (r : Reg) : out.readReg64 r = (keyGate clipped).readReg64 r :=
    (projection_read64 out r).symm.trans ((congrArg (fun st : State => st.readReg64 r) projected).symm.trans
      (projection_read64 (keyGate clipped) r))
  obtain ⟨pc, sp, _, live, result⟩ := keyGate_effect clipped
  have outPC : out.pc = (keyGate clipped).pc := by
    simpa only [projection_pc] using (congrArg State.pc projected).symm
  have outSP : out.sp = (keyGate clipped).sp := by
    simpa only [projection_sp] using (congrArg State.sp projected).symm
  have outLive : out.status = (keyGate clipped).status := by
    simpa only [projection_status] using (congrArg State.status projected).symm
  have clippedPlatform : NativeABIFields before clipped := ⟨rfl, rfl, rfl, rfl⟩
  have platform : NativeABIFields before out := Crypto.Ed25519.PointEncode.ARM64.platformCompose clippedPlatform
    (Crypto.Ed25519.PointEncode.ARM64.platformCompose (keyPlatform clipped)
      (Crypto.Ed25519.Sign.ARM64.Expander.platformFromProjection projected.symm))
  have values := keyRegisters clipped
  have registers : out.readReg64 .x19 = before.readReg64 .x19 ∧
      out.readReg64 .x20 = before.readReg64 .x20 ∧ out.readReg64 .x21 = before.readReg64 .x21 ∧
      out.readReg64 .x22 = before.readReg64 .x22 :=
    ⟨(equalReg _).trans values.1, (equalReg _).trans values.2.1,
      (equalReg _).trans values.2.2.1, (equalReg _).trans values.2.2.2⟩
  have correctPC : out.pc = base + BitVec.ofNat 64 (if before.readReg64 .x0 == 0 then 72 else 384) := by
    have agrees : clipped.readReg64 .x0 = before.readReg64 .x0 := rfl
    rw [outPC, pc, agrees, show clipped.pc = before.pc from rfl, cursor.pc]
    by_cases valid : before.readReg64 .x0 = 0
    · rw [if_pos valid, if_pos (beq_iff_eq.mpr valid), BitVec.add_assoc]
      rfl
    · rw [if_neg valid, if_neg (fun h => valid (beq_iff_eq.mp h)), BitVec.add_assoc]
      rfl
  have correctResult : out.readReg64 .x0 = (if before.readReg64 .x0 == 0 then 0 else 5) := by
    rw [equalReg, result, show clipped.readReg64 .x0 = before.readReg64 .x0 from rfl]
    simp only [beq_iff_eq]
  have proper : Schedule env tick ⟨before, fpcr⟩ (keyTrace base before.sp (before.readReg64 .x0 == 0))
      ⟨out, fpcr⟩ := run fpcr
  exact ⟨out, proper, cursor.advance q proper correctPC (outLive.trans (live.trans cursor.live))
    (outSP.trans sp) registers platform (fun p owned _ => keep p owned id), correctResult,
    fun p owned => keep p owned id⟩

end Crypto.Ed25519.Verify.ARM64
