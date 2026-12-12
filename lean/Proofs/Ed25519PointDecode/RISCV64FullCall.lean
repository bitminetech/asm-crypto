import Proofs.Ed25519PointDecode.RISCV64SignedCall

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees OpSchedule SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction BorrowedSailTrace)
open Crypto.Poly1305.RISCV64 (execute execute_perm callerLeave)
open Crypto.Ed25519.PointEncode.ARM64 (slice_inside disjointSlices)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open EthLib.Base.ByteOrder (toLE ofLE)
open PointEncode (Encoding)

theorem DecoderGeometry.rejectSigned {base : Addr} {scope : BorrowScope} {s state : CPU} {raw : Encoding} {corrected : Bool}
    {front : List (List Access)} (c : DecoderGeometry base scope s)
    (canonical : ¬PointEncode.prime ≤ canonicalInteger s % 2^255)
    (rootChoice : selectedRoot (toLE 32 (canonicalInteger s % 2^255)) = some (corrected, raw))
    (signedChoice : signCalls (canonicalInteger s / 2^255) (freeze raw) = none)
    (entered : SignedCall base scope s state none front
      (rootFinishParts (toLE 32 (canonicalInteger s % 2^255)) corrected ++
        signParts (canonicalInteger s / 2^255) (freeze raw)))
    (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m s) :
    RejectedCall base scope env tick m s := by
  have site : state.pc = base + 556#64 := entered.pc
  have even : base.toNat % 2 = 0 := by have h := c.baseAligned; omega
  have exitPath := rejectSailPath entered.context.wrapper site (evenSite even (by decide) site)
    entered.context.rights (c.rejectData entered.path.permissions (fun p h => entered.path.keepsRead p 1 h) entered.sp)
  obtain ⟨next, actual, run, agrees, borrow, sys⟩ :=
    (entered.path.append exitPath).schedule env tick s (BorrowAgreement.refl _ _) m board view
  obtain ⟨exit, status, stack, regs, memory⟩ := rejectWithSavedFrame c.frameRAM.noWrap entered.sp entered.saves
  have reg (r : BitVec 5) : actual.reg r = (execute (rejectStatus :: callerLeave 352) state).reg r := by
    simp only [CPU.reg, borrow.registers]
  refine ⟨_, next, actual, run, agrees, sys, ?_, ⟨_, entered.path.append exitPath, borrow⟩, borrow.pc.symm.trans exit, (reg _).trans status,
    (reg _).trans stack, fun i => (reg _).trans (regs i), ?_, ?_⟩
  · simp only [List.length_append, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
    have a := entered.count
    have b : (rejectStatus :: callerLeave 352).length ≤ 64 := by decide +kernel
    omega
  · intro p owned outside
    exact (borrow.memory p owned).symm.trans ((congrArg (·.cells p) memory).trans (entered.outside p outside))
  · obtain ⟨early, tail, eq, cand, observed⟩ := entered.observed
    have final := PublicTrace.single (PublicPart.localControl .reject (by decide) (by decide) site entered.sp)
    rw [DecoderObservations, if_neg canonical, afterPrefix_some rootChoice signedChoice]
    exact ⟨early, _, by rw [eq, List.append_assoc]; rfl, cand, observed.append final⟩

structure AcceptedCall (base : Addr) (scope : BorrowScope) (env : MemorySchedule scope.protected)
    (tick : Nat) (m : Machine) (s : CPU) (x y : Encoding) : Prop where
  scheduled : ∃ events next actual,
    OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env tick m s events next actual ∧
    StateAgrees next actual ∧ SystemRegistersAgree m next ∧ events.length ≤ 23 * fieldStageBound + 384 ∧
    (∃ serial, BorrowedSailTrace scope.protected s events serial ∧ BorrowAgreement scope.protected serial actual) ∧
    SuccessfulPoint s actual (s.reg 11#5) x y ∧
    (∀ p, scope.protected p → ¬(storageArea s).Contains p → ¬(callOutput s).Contains p →
      actual.mem.cells p = s.mem.cells p) ∧ DecoderObservations base s events

theorem DecoderGeometry.acceptSigned {base : Addr} {scope : BorrowScope} {s state : CPU}
    {x : Encoding} {front : List (List Access)} (c : DecoderGeometry base scope s)
    (canonical : ¬PointEncode.prime ≤ canonicalInteger s % 2^255)
    (rootChoice : selectedRoot (toLE 32 (canonicalInteger s % 2^255)) = some (corrected, raw))
    (signedChoice : signCalls (canonicalInteger s / 2^255) (freeze raw) = some x)
    (entered : SignedCall base scope s state (some x) front
      (rootFinishParts (toLE 32 (canonicalInteger s % 2^255)) corrected ++
        signParts (canonicalInteger s / 2^255) (freeze raw)))
    (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m s) :
    AcceptedCall base scope env tick m s x (toLE 32 (canonicalInteger s % 2^255)) := by
  have site : state.pc = base + 474#64 := entered.pc
  have place := c.outputPlacement entered.path.permissions entered.sp entered.pointer
  have data := c.outputData entered.path.permissions (fun p h => entered.path.keepsRead p 1 h)
    entered.sp entered.pointer
  obtain ⟨written, back, coords⟩ := writePointSail entered.context place site (entered.x x rfl) entered.y data entered.sp entered.pointer
  have stack := coords.stack.trans entered.sp
  have result : resultArea state = callOutput s := congrArg (fun p => (⟨p, 128⟩ : Region)) entered.pointer
  have saves (p : Addr) (saved : (saveArea s).Contains p) :
      written.mem.cells p = (savedFrame s).mem.cells p := by
    have outside : ¬(resultArea state).Contains p := by
      intro hit
      apply c.stackOutput p
      rw [saveInStorage] at saved
      exact ⟨slice_inside c.stack.ram.noWrap (by change 624 + 104 ≤ 736; decide) (by decide) p saved,
        result ▸ hit⟩
    exact (coords.frame p outside (c.savedOutsideNested entered.sp saved)).trans (entered.saves p saved)
  have allWritten := entered.path.append coords.sail
  let ready := execute successEdge written
  have readySP : ready.reg 2#5 = (frameArea s).base := (successEdge_effect written).2.2.1.trans stack
  have leave := c.leaveData (state := ready) (fun p => (execute_perm successEdge written p).trans (allWritten.permissions p))
    (fun p h => executeKeepsRead successEdge written p 1 (allWritten.keepsRead p 1 h)) readySP
  obtain ⟨observed, next, actual, run, agrees, sys, count, serial, point, keeps, tail, eq, observedTail⟩ :=
    successWithSavedFrame entered.path entered.count entered.context place coords c.frameRAM.noWrap stack saves
      (fun p h => Or.inr (c.outputScope p (result ▸ h))) leave env tick m board view
  refine ⟨observed, next, actual, run, agrees, sys, count, serial, entered.pointer ▸ point, ?_, ?_⟩
  · intro p owned outsideStack outsidePoint
    have outside : ¬(resultArea state).Contains p := fun h => outsidePoint (result ▸ h)
    have nested : ¬(powerScratch state).Contains p := by
      rw [powerStorage entered.sp]
      exact fun h => outsideStack (slice_inside c.stack.ram.noWrap
        (by change 0 + 272 ≤ 736; decide) (by decide) p h)
    exact (keeps p owned outside nested).trans (entered.outside p outsideStack)
  · obtain ⟨early, signSeen, frontEq, cand, signTrace⟩ := entered.observed
    rw [DecoderObservations, if_neg canonical, afterPrefix_some rootChoice signedChoice]
    exact ⟨early, _, by rw [eq, frontEq, List.append_assoc], cand, signTrace.append observedTail⟩

def NativeResult (base : Addr) (scope : BorrowScope) (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (s : CPU) : Option (Encoding × Encoding × Encoding × Encoding) → Prop
  | none => RejectedCall base scope env tick m s
  | some (x, y, _, _) => AcceptedCall base scope env tick m s x y

attribute [local irreducible] freeze mul signCalls candidateCalls selectedRoot checkRoot canonicalInteger decodeCalls NativeResult in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem DecoderGeometry.decodeFromOriginal {base : Addr} {scope : BorrowScope} {s : CPU}
    (c : DecoderGeometry base scope s) (pc : s.pc = base)
    (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m s) :
    NativeResult base scope env tick m s (decodeCalls (fieldAt s (s.reg 10#5))) := by
  have eqY : PointDecode.y (fieldAt s (s.reg 10#5)) = canonicalInteger s % 2^255 := by
    unfold PointDecode.y
    rw [referenceEncoding]
  have eqSign : PointDecode.sign (fieldAt s (s.reg 10#5)) = canonicalInteger s / 2^255 := by
    unfold PointDecode.sign
    rw [referenceEncoding]
  let enc := fieldAt s (s.reg 10#5)
  let ordinate := toLE 32 (canonicalInteger s % 2^255)
  let bit := canonicalInteger s / 2^255
  change PointDecode.y enc = _ at eqY
  change PointDecode.sign enc = _ at eqSign
  by_cases invalid : canonicalInteger s % 2^255 ≥ PointEncode.prime
  · have result : decodeCalls enc = none := by
      simp only [decodeCalls, eqY, if_pos invalid]
    rw [result, NativeResult]
    exact c.rejectRange pc invalid env tick m board view
  · have canonical := Nat.lt_of_not_ge invalid
    have ref := selectedRoot_reference ordinate
    cases root : selectedRoot ordinate with
    | none =>
      rw [root] at ref
      have noneRoot : checkRoot (candidateCalls ordinate) = none := ref.symm
      have result : decodeCalls enc = none := by
        simp only [decodeCalls, eqY, if_neg invalid]
        change (checkRoot (candidateCalls ordinate)).bind _ = _
        rw [noneRoot]
        rfl
      rw [result, NativeResult]
      exact c.rejectNonsquare pc canonical root env tick m board view
    | some hit =>
      rcases hit with ⟨corrected, raw⟩
      rw [root] at ref
      have rootBytes : checkRoot (candidateCalls ordinate) = some (freeze raw) := ref.symm
      obtain ⟨state, events, entered⟩ := c.signed (raw := raw) (corrected := corrected) pc canonical root
      have eqResult : decodeCalls enc =
          (signCalls bit (freeze raw)).bind (fun x => some (x, ordinate, PointDecode.one, mul x ordinate)) := by
        simp only [decodeCalls, eqY, eqSign, if_neg invalid]
        change (checkRoot (candidateCalls ordinate)).bind _ = _
        rw [rootBytes]
        rfl
      rw [eqResult]
      change SignedCall base scope s state (signCalls bit (freeze raw)) events _ at entered
      cases sign : signCalls bit (freeze raw) with
      | none =>
        rw [sign] at entered
        simp only [Option.bind_none, NativeResult]
        exact c.rejectSigned invalid root sign entered env tick m board view
      | some x =>
        rw [sign] at entered
        simp only [Option.bind_some, NativeResult]
        exact c.acceptSigned invalid root sign entered env tick m board view

end Crypto.Ed25519.PointDecode.RISCV64
