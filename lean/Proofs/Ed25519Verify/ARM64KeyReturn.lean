import Proofs.Ed25519Verify.ARM64KeySchedule

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointDecode.ARM64 (rawEncoding)
open Crypto.Ed25519.PointDecode (decodeCalls)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure Returned (root out : State) (status : BitVec 64) : Prop where
  sp : out.sp = root.sp
  pc : out.pc = root.readReg64 .lr
  abi : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = root.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = root.readReg64 .x18
  vectors : out.vregs = root.vregs
  fpsr : out.fpsr = root.fpsr
  tls : out.tpidrEl0 = root.tpidrEl0
  statusValue : out.readReg64 .x0 = status
  live : out.status = .Running

theorem finish_pair {base scopeL scopeR s t a b text statusL statusR}
    {envL : BorrowEnvironment scopeL (fun _ => True)} {envR : BorrowEnvironment scopeR (fun _ => True)}
    (q : PreludeInput base scopeL s text) (r : PreludeInput base scopeR t text)
    (aCursor : RootCursor base scopeL s a 384) (bCursor : RootCursor base scopeR t b 384)
    (sp : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr)
    (leftStatus : a.readReg64 .x0 = statusL) (rightStatus : b.readReg64 .x0 = statusR)
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ l w, Schedule envL tickL ⟨a, fpcrL⟩ (restoreTrace a.pc a.sp (s.readReg64 .lr)) ⟨l, fpcrL⟩ ∧
      Schedule envR tickR ⟨b, fpcrR⟩ (restoreTrace a.pc a.sp (s.readReg64 .lr)) ⟨w, fpcrR⟩ ∧
      Returned s l statusL ∧ Returned t w statusR ∧
      (∀ p, scopeL.protected p → l.mem.cells p = a.mem.cells p) ∧
      (∀ p, scopeR.protected p → w.mem.cells p = b.mem.cells p) := by
  obtain ⟨l, dl, ls, lp, lab, lx, lv, lf, lt, lresult, llive, lkeep⟩ :=
    exit_scheduled (aCursor.exitInput q) envL tickL
  obtain ⟨w, dr, rs, rp, rab, rx, rv, rf, rt, rresult, rlive, rkeep⟩ :=
    exit_scheduled (bCursor.exitInput r) envR tickR
  have pcEq : a.pc = b.pc := aCursor.pc.trans bCursor.pc.symm
  have stack : a.sp = b.sp := aCursor.sp.trans ((congrArg (· - 704#64) sp).trans bCursor.sp.symm)
  exact ⟨l, w, dl fpcrL, by rw [pcEq, stack, link]; exact dr fpcrR,
    ⟨ls, lp, lab, lx.trans aCursor.platform, lv.trans aCursor.vectors, lf.trans aCursor.fpsr,
      lt.trans aCursor.tls, lresult.trans leftStatus, llive⟩,
    ⟨rs, rp, rab, rx.trans bCursor.platform, rv.trans bCursor.vectors, rf.trans bCursor.fpsr,
      rt.trans bCursor.tls, rresult.trans rightStatus, rlive⟩,
    lkeep, rkeep⟩

attribute [local irreducible] decodeCalls rawEncoding in
set_option maxRecDepth 12000 in
theorem invalidKey_pair {base scopeL scopeR s t text}
    (q : PreludeInput base scopeL s text) (r : PreludeInput base scopeR t text)
    (sp : s.sp = t.sp) (key : s.readReg64 .x0 = t.readReg64 .x0)
    (link : s.readReg64 .lr = t.readReg64 .lr) (bytes : rawEncoding s = rawEncoding t)
    (bad : decodeCalls (rawEncoding s) = none)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) (fpcrL fpcrR : BitVec 32) :
    ∃ l w events, Schedule envL tickL ⟨s, fpcrL⟩ events ⟨l, fpcrL⟩ ∧
      Schedule envR tickR ⟨t, fpcrR⟩ events ⟨w, fpcrR⟩ ∧
      Returned s l 5 ∧ Returned t w 5 ∧
      (∀ p, scopeL.protected p → ¬(localFrame s.sp).Contains p → l.mem.cells p = s.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(localFrame t.sp).Contains p → w.mem.cells p = t.mem.cells p) ∧
      events.length ≤ (preludeTrace base s.sp).length + Crypto.Ed25519.PointDecode.ARM64.instructionBound + 11 := by
  obtain ⟨a, b, e, ap, bp, ka, kb, count⟩ :=
    decode_pair q r sp key bytes envL envR tickL tickR fpcrL fpcrR
  have statusA : a.readReg64 .x0 = 5 := by simpa only [bad, Option.isSome_none, Bool.false_eq_true, if_false] using ka.status
  have statusB : b.readReg64 .x0 = 5 := by
    simpa only [← bytes, bad, Option.isSome_none, Bool.false_eq_true, if_false] using kb.status
  have noA : (a.readReg64 .x0 == 0) = false := by rw [statusA]; rfl
  have noB : (b.readReg64 .x0 == 0) = false := by rw [statusB]; rfl
  obtain ⟨a', pa, ac, ar, ak⟩ := keyGate_scheduled q ka.cursor envL (tickL + e.length) fpcrL
  obtain ⟨b', pb, bc, br, bk⟩ := keyGate_scheduled r kb.cursor envR (tickR + e.length) fpcrR
  rw [noA] at pa ac ar
  rw [noB] at pb bc br
  have stack : a.sp = b.sp := ka.cursor.sp.trans ((congrArg (· - 704#64) sp).trans kb.cursor.sp.symm)
  have brPath : Schedule envR (tickR + e.length) ⟨b, fpcrR⟩ (keyTrace base a.sp false) ⟨b', fpcrR⟩ := by
    rw [stack]
    exact pb
  obtain ⟨l, w, retL, retR, lAbi, rAbi, lk, rk⟩ :=
    finish_pair (envL := envL) (envR := envR) q r ac bc sp link ar br
      (tickL + (e ++ keyTrace base a.sp false).length) (tickR + (e ++ keyTrace base a.sp false).length) fpcrL fpcrR
  refine ⟨l, w, _, (ap.append pa).append retL, (bp.append brPath).append retR, lAbi, rAbi,
    fun p own outside => (lk p own).trans ((ak p own).trans (ka.cursor.externalCells p own outside)),
    fun p own outside => (rk p own).trans ((bk p own).trans (kb.cursor.externalCells p own outside)), ?_⟩
  simp only [List.length_append, keyTrace, Bool.false_eq_true, if_false, List.length_cons, List.length_nil,
    restoreTrace]
  omega

end Crypto.Ed25519.Verify.ARM64
