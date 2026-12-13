import Proofs.Ed25519Verify.RISCV64PointValues
import Proofs.Ed25519Verify.RISCV64FinishStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort hiding decode
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PointDecode (decodeCalls decodeCalls_value)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Reference.Ed25519VerifyRFC (reference decode)
open Crypto.ARM64.Imported (caller_region_contains_offset canWrite_cells_eq)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def callBound (bytes : Nat) := keyLimit + 3 + 19 + 20000 * bytes + 6000000

structure PairedOutcome {base scopeL scopeR s t text}
    (a : EntryInput base scopeL s text) (b : EntryInput base scopeR t text)
    (envL : Environment scopeL) (envR : Environment scopeR) (tickL tickR : Nat) (m n : Machine) : Prop where
  execution :
    ∃ ev nextL nextR outL outR,
      Progress scopeL envL tickL m s ev nextL outL ∧ Progress scopeR envR tickR n t ev nextR outR ∧
      Outcome scopeL s outL (specification a) ∧ Outcome scopeR t outR (specification b) ∧
      ev.length ≤ callBound a.message.bytes.size

def AcceptedTail : Prop :=
  ∀ {base scopeL scopeR s t text} {a : EntryInput base scopeL s text} {b : EntryInput base scopeR t text}
    {envL envR tickL tickR m n beginL beginR nowL nowR l r pre},
    ∀ (left : WorkCursor a envL tickL m beginL pre nowL l)
      (right : WorkCursor b envR tickR n beginR pre nowR r) (same : SamePublic a b)
      (pcL : l.pc = base + 152#64) (pcR : r.pc = base + 152#64)
      (tableL : l.reg 28#5 = base + 0x1728#64) (tableR : r.reg 28#5 = base + 0x1728#64)
      (savedL : Saved s beginL) (savedR : Saved t beginR)
      (flagL : WriteArea (workScope s scopeL) beginL (flagArea s))
      (flagR : WriteArea (workScope t scopeR) beginR (flagArea t))
      (boardL : ScalarBoard nowL) (boardR : ScalarBoard nowR)
      (keyL keyR : PointMul.Affine)
      (goodL : PointEncode.WellFormed (pointAt l (l.reg 2#5)))
      (goodR : PointEncode.WellFormed (pointAt r (r.reg 2#5)))
      (decodedL : decode (publicKeyBytes s) = some keyL)
      (decodedR : decode (publicKeyBytes t) = some keyR)
      (repL : PointMul.normalize (pointAt l (l.reg 2#5)) goodL = keyL)
      (repR : PointMul.normalize (pointAt r (r.reg 2#5)) goodR = keyR)
      (smallL : ofLE (fieldAt s (s.reg 12#5 + 32#64)) < ScalarAdd.order)
      (smallR : ofLE (fieldAt t (t.reg 12#5 + 32#64)) < ScalarAdd.order),
      ∃ ev nextL nextR outL outR,
        Progress (workScope s scopeL) envL tickL m beginL (pre ++ ev) nextL outL ∧
        Progress (workScope t scopeR) envR tickR n beginR (pre ++ ev) nextR outR ∧
        Outcome scopeL s outL (specification a) ∧ Outcome scopeR t outR (specification b) ∧
        ev.length ≤ 20000 * a.message.bytes.size + 6000000

private theorem old_flag {root after : CPU} {scope : BorrowScope} (w : WriteArea scope root (flagArea root))
    (keep : ∀ p, scope.protected p → (flagArea root).Contains p → after.mem.cells p = root.mem.cells p) :
    after.mem.read64 (root.reg 13#5) = root.mem.read64 (root.reg 13#5) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  have hp := caller_region_contains_offset _ w.ram.noWrap i.val i.isLt
  exact keep _ (.inr (w.owns _ hp)) hp

private theorem flag_orig {base scope root text} (q : EntryInput base scope root text) {entered : CPU}
    (keep : ∀ p, scope.protected p → ¬(rootFrame root).Contains p → entered.mem.cells p = root.mem.cells p) :
    WriteArea (workScope root scope) entered (flagArea root) := by
  refine ⟨q.key.flag.ram, fun _ => Or.inr, ?_⟩
  intro p hit
  rw [canWrite_cells_eq _ _ _ _ (fun i hi => by
    have zero : i = 0 := by omega
    simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      keep p (.inr (q.key.flag.owns _ hit)) (fun hc => q.key.flagStack _ ⟨hit, hc⟩))]
  exact q.key.flag.write p hit

private theorem failed_decode_spec {base scope root text} (q : EntryInput base scope root text)
    (bad : decodeCalls (publicKeyBytes root) = none) :
    specification q = ⟨5, none⟩ := by
  have noPoint := decodeCalls_value (publicKeyBytes root)
  rw [bad] at noPoint
  unfold specification reference
  rw [show decode (fieldAt root (root.reg 10#5)) = none from decode_rejected noPoint.symm]

private theorem large_scalar_spec {base scope root text} (q : EntryInput base scope root text)
    {key : PointMul.Affine} (good : decode (publicKeyBytes root) = some key)
    (large : ¬ofLE (fieldAt root (root.reg 12#5 + 32#64)) < ScalarAdd.order) :
    specification q = ⟨0, some false⟩ := by
  unfold specification reference
  rw [show decode (fieldAt root (root.reg 10#5)) = some key from good]
  exact if_pos (Nat.le_of_not_gt large)

attribute [local irreducible] decodeCalls fieldAt decode reference in
theorem full_from_accepted (accepted : AcceptedTail) {base scopeL scopeR s t text}
    (a : EntryInput base scopeL s text) (b : EntryInput base scopeR t text) (same : SamePublic a b)
    (envL : Environment scopeL) (envR : Environment scopeR) (tickL tickR : Nat)
    (m n : Machine) (boardL : ScalarBoard m) (boardR : ScalarBoard n)
    (stateL : StateAgrees m s) (stateR : StateAgrees n t) :
    PairedOutcome a b envL envR tickL tickR m n := by
  obtain ⟨inL, inR, startL, startR, u, v, head, runL, runR, abiL, abiR, valL, valR,
    locL, locR, pcL, pcR, savedL, savedR, frameL, frameR, headCost, gpL, gpR⟩ :=
      decode_root_pair a.key b.key same.decode envL envR tickL tickR m n boardL boardR stateL stateR
  let beginL := WorkCursor.beginAt (q := a) runL locL gpL frameL
  let beginR := WorkCursor.beginAt (q := b) runR locR gpR frameR
  have keyEq : publicKeyBytes s = publicKeyBytes t := same.decode.keyBytes
  have resultEq := congrArg decodeCalls keyEq
  have statusEq : u.reg 10#5 = v.reg 10#5 := by
    rw [valL.status, valR.status, show decodeCalls (fieldAt s (s.reg 10#5)) =
      decodeCalls (fieldAt t (t.reg 10#5)) from resultEq]
  obtain ⟨gate, stepL, stepR, l, r, left, right, nextL, nextR, statusL, statusR, keptL, keptR, gateCost⟩ :=
    key_gate_pair beginL beginR pcL pcR statusEq (boardL.of_system runL.system) (boardR.of_system runR.system)
  change WorkCursor a _ _ _ _ gate stepL l at left
  change WorkCursor b _ _ _ _ gate stepR r at right
  have boardAtL := (boardL.of_system runL.system).of_system left.run.system
  have boardAtR := (boardR.of_system runR.system).of_system right.run.system
  constructor
  cases e : decodeCalls (publicKeyBytes s) with
  | none =>
    have eR : decodeCalls (publicKeyBytes t) = none := resultEq.symm.trans e
    have statusU : u.reg 10#5 = 5#64 := by rw [valL.status, show decodeCalls (fieldAt s (s.reg 10#5)) = none from e]; rfl
    have statusV : v.reg 10#5 = 5#64 := statusEq.symm.trans statusU
    simp only [statusU, statusV, show ¬(5#64 = 0#64) by decide, if_false] at nextL nextR statusL statusR
    obtain ⟨tail, doneL, doneR, outL, outR, finiL, finiR, retL, retR, _, _, _, _, count, endL, endR⟩ :=
      work_return_pair left right savedL savedR nextL nextR statusL statusR same boardAtL boardAtR
    have cellL (p) (h : scopeL.protected p) (other : ¬(rootFrame s).Contains p) :=
      (endL p h).trans ((keptL p h).trans (frameL p h other))
    have cellR (p) (h : scopeR.protected p) (other : ¬(rootFrame t).Contains p) :=
      (endR p h).trans ((keptR p h).trans (frameR p h other))
    have valueL : Outcome scopeL s outL (specification a) := by
      rw [failed_decode_spec a e]
      exact ⟨retL, old_flag a.key.flag (fun p h hit => cellL p h (fun no => a.key.flagStack _ ⟨hit,no⟩)),
        fun p h away _ => cellL p h away⟩
    have valueR : Outcome scopeR t outR (specification b) := by
      rw [failed_decode_spec b eR]
      exact ⟨retR, old_flag b.key.flag (fun p h hit => cellR p h (fun no => b.key.flagStack _ ⟨hit,no⟩)),
        fun p h away _ => cellR p h away⟩
    refine ⟨head ++ (gate ++ tail), doneL, doneR, outL, outR,
      runL.append (finiL.embed a.workContained), runR.append (finiR.embed b.workContained), valueL, valueR, ?_⟩
    simp only [List.length_append, callBound]
    omega
  | some point =>
    obtain ⟨x,y,z,w⟩ := point
    have eR : decodeCalls (publicKeyBytes t) = some (x,y,z,w) := resultEq.symm.trans e
    have statusU : u.reg 10#5 = 0#64 := by rw [valL.status, show decodeCalls (fieldAt s (s.reg 10#5)) = some (x,y,z,w) from e]; rfl
    have statusV : v.reg 10#5 = 0#64 := statusEq.symm.trans statusU
    simp only [statusU, statusV, if_true] at nextL nextR
    obtain ⟨sigL, poolL, scalarL, constL⟩ := left.scalarResources
    obtain ⟨sigR, poolR, scalarR, constR⟩ := right.scalarResources
    obtain ⟨gateS, cellL, cellR, c, d, readyL, readyR, edgeL, edgeR, tableL, tableR, gateSCount, cellsL, cellsR⟩ :=
      scalar_stage_pair left right nextL nextR same sigL sigR poolL poolR scalarL scalarR constL constR boardAtL boardAtR
    obtain ⟨keyL, goodL, keyEqL, repL⟩ := decoded_point abiL valL e
    obtain ⟨keyR, goodR, keyEqR, repR⟩ := decoded_point abiR valR eR
    have boardC := (boardL.of_system runL.system).of_system readyL.run.system
    have boardD := (boardR.of_system runR.system).of_system readyR.run.system
    have permissionL := flag_orig a frameL
    have permissionR := flag_orig b frameR
    by_cases small : ofLE (fieldAt s (s.reg 12#5 + 32#64)) < ScalarAdd.order
    · have smallR : ofLE (fieldAt t (t.reg 12#5 + 32#64)) < ScalarAdd.order := by rwa [← same.scalar]
      rw [if_pos small] at edgeL
      rw [if_pos smallR] at edgeR
      have unchangedL : pointAt c (c.reg 2#5) = pointAt u (u.reg 2#5) := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          slotPoint_eq 0 readyL.locals.1 locL.1 readyL.stack.ram (by decide) (fun p hp =>
            let within := Crypto.HMACSHA256.regionSlice_inside _ 1280 128 readyL.stack.ram.noWrap
              (by change _ ≤ 2000; decide) p hp
            (cellsL p (a.holdsWork p within)).trans (Crypto.ARM64.Imported.read8_of_cell _ (keptL p
              (.inr (a.key.caller.ownsStack p within)))))
      have unchangedR : pointAt d (d.reg 2#5) = pointAt v (v.reg 2#5) := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          slotPoint_eq 0 readyR.locals.1 locR.1 readyR.stack.ram (by decide) (fun p hp =>
            let within := Crypto.HMACSHA256.regionSlice_inside _ 1280 128 readyR.stack.ram.noWrap
              (by change _ ≤ 2000; decide) p hp
            (cellsR p (b.holdsWork p within)).trans (Crypto.ARM64.Imported.read8_of_cell _ (keptR p
              (.inr (b.key.caller.ownsStack p within)))))
      obtain ⟨tail, doneL, doneR, outL, outR, finiL, finiR, valueL, valueR, tailCost⟩ :=
        accepted readyL readyR same edgeL edgeR tableL tableR savedL savedR permissionL permissionR
          boardC boardD keyL keyR (unchangedL.symm ▸ goodL) (unchangedR.symm ▸ goodR)
          keyEqL keyEqR (by simp only [unchangedL]; exact repL) (by simp only [unchangedR]; exact repR) small smallR
      refine ⟨_, doneL, doneR, outL, outR, runL.append (finiL.embed a.workContained),
        runR.append (finiR.embed b.workContained), valueL, valueR, ?_⟩
      simp only [List.length_append, callBound]
      omega
    · have largeR : ¬ofLE (fieldAt t (t.reg 12#5 + 32#64)) < ScalarAdd.order := by rwa [← same.scalar]
      rw [if_neg small] at edgeL
      rw [if_neg largeR] at edgeR
      obtain ⟨flag, flL, flR, nextL, nextR, cursorL, cursorR, atL, atR, rcL, rcR, flagL, flagR, flagCost⟩ :=
        flag_stage_pair readyL readyR .rejected edgeL edgeR same permissionL permissionR boardC boardD
      obtain ⟨tail, doneL, doneR, outL, outR, finiL, finiR, valL, valR, memL, memR, otherL, otherR, count, _, _⟩ :=
        work_return_pair cursorL cursorR savedL savedR atL atR rcL rcR same
          ((boardL.of_system runL.system).of_system cursorL.run.system)
          ((boardR.of_system runR.system).of_system cursorR.run.system)
      have valueL : Outcome scopeL s outL (specification a) := by
        rw [large_scalar_spec a keyEqL small]
        exact ⟨valL, memL.trans flagL, fun p h frame apart => otherL p h frame (apart.resolve_left (by decide))⟩
      have valueR : Outcome scopeR t outR (specification b) := by
        rw [large_scalar_spec b keyEqR largeR]
        exact ⟨valR, memR.trans flagR, fun p h frame apart => otherR p h frame (apart.resolve_left (by decide))⟩
      refine ⟨_, doneL, doneR, outL, outR, runL.append (finiL.embed a.workContained),
        runR.append (finiR.embed b.workContained), valueL, valueR, ?_⟩
      simp only [List.length_append, callBound]
      omega

end Crypto.Ed25519.Verify.RISCV64
