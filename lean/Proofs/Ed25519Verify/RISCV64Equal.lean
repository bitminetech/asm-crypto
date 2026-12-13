import Proofs.Ed25519Verify.RISCV64ComparisonStage
import Proofs.Ed25519Verify.RISCV64GateComposition

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PointEncode (WellFormed fields)
open Crypto.Ed25519.PublicKey (basePointBytes basePointBytes_formed)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Reference.Ed25519VerifyRFC (decode Result)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

private theorem zero_value : ofLE (toLE 32 0) = 0 := by decide +kernel

private theorem negative_valid {start out : CPU} (neg : Negated start out)
    (good : WellFormed (keyProduct start)) : WellFormed (keyProduct out) := by
  obtain ⟨res, _⟩ := negation_result (keyProduct start) (keyProduct out) (toLE 32 0)
    good zero_value neg.x neg.y neg.z neg.t
  exact res

private theorem normalize_eq {p q : PointEncode.PointBytes} (same : p = q)
    (vp : WellFormed p) (vq : WellFormed q) : PointMul.normalize p vp = PointMul.normalize q vq := by
  subst q
  rfl

attribute [local irreducible] pointAt fieldAt PointEncode.fields PointDouble.fromBytes

private theorem accepted_value {base scope root text} (a : EntryInput base scope root text)
    {decoded reduced prod neg sum out : CPU} {key : PointMul.Affine}
    (good : WellFormed (pointAt decoded (decoded.reg 2#5)))
    (d : decode (publicKeyBytes root) = some key)
    (rep : PointMul.normalize (pointAt decoded (decoded.reg 2#5)) good = key)
    (small : ofLE (signatureS root) < ScalarAdd.order)
    (input : pointAt reduced (reduced.reg 2#5) = pointAt decoded (decoded.reg 2#5))
    (products : ProductValues root reduced prod a.message.bytes)
    (negation : Negated prod neg) (addition : SumValue neg sum)
    (encoded : fieldAt out (out.reg 2#5) = (PointEncode.reference (sumPoint sum)).2) :
    specification a = ⟨0, some (decide (fieldAt out (out.reg 2#5) = signatureR root))⟩ := by
  have keyRep : PointMul.normalize (pointAt reduced (reduced.reg 2#5)) products.formed = key :=
    (normalize_eq input products.formed good).trans rep
  have add := addition.value.trans (congrArg (fun point =>
    PublicKey.add (fields point).point (fields (keyProduct neg)).point) negation.base)
  rw [encoded]
  exact accepted_composition (publicKeyBytes root) (signatureR root) (signatureS root) a.message.bytes key
    (pointAt reduced (reduced.reg 2#5)) (baseProduct prod) (keyProduct prod) (keyProduct neg) (sumPoint sum)
    products.formed (verifyDigest root a.message.bytes) _ (toLE 32 0) d keyRep small rfl rfl
    products.base products.key zero_value negation.x negation.y negation.z negation.t add

private theorem accepted : AcceptedTail := by
  intro base scopeL scopeR s t text a b envL envR tickL tickR m n beginL beginR nowL nowR l r pre
    left right same pcL pcR tableL tableR savedL savedR flagL flagR boardL boardR keyL keyR goodL goodR
    decodedL decodedR repL repR smallL smallR
  obtain ⟨e, _, _, _, _, dl, dr, dpl, dpr, dvl, dvr, dkl, dkr, ne⟩ :=
    digest_stage_pair left right pcL pcR tableL tableR same boardL boardR
  obtain ⟨f, _, _, _, _, pl, pr, ppl, ppr, ⟨pvl⟩, ⟨pvr⟩, nf⟩ :=
    products_stage_pair dl dr dpl dpr dvl dvr (dkl.symm ▸ goodL) (dkr.symm ▸ goodR) same
      (boardL.of_system (fun reg h => (dl.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (dr.run.system reg h).trans (right.run.system reg h).symm))
  obtain ⟨g, _, _, _, _, nl, nr, npl, npr, nvl, nvr, ng⟩ :=
    negation_stage_pair pl pr ppl ppr same
      (boardL.of_system (fun reg h => (pl.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (pr.run.system reg h).trans (right.run.system reg h).symm))
  obtain ⟨h, _, _, _, _, al, ar, apl, apr, avl, avr, nh⟩ :=
    addition_stage_pair nl nr npl npr same
      (boardL.of_system (fun reg h => (nl.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (nr.run.system reg h).trans (right.run.system reg h).symm))
      (nvl.base.symm ▸ pvl.base.1) (nvr.base.symm ▸ pvr.base.1)
      (negative_valid nvl pvl.key.1) (negative_valid nvr pvr.key.1)
  obtain ⟨i, _, _, _, _, el, er, epl, epr, evl, evr, ni⟩ :=
    encoding_stage_pair al ar apl apr same
      (boardL.of_system (fun reg h => (al.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (ar.run.system reg h).trans (right.run.system reg h).symm))
      avl.valid avr.valid
  have specL := accepted_value a goodL decodedL repL smallL dkl pvl nvl avl evl
  have specR := accepted_value b goodR decodedR repR smallR dkr pvr nvr avr evr
  obtain ⟨j, _, _, _, _, cl, cr, cpl, cpr, cvl, cvr, nj⟩ :=
    comparison_stage_pair el er epl epr same
      (boardL.of_system (fun reg h => (el.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (er.run.system reg h).trans (right.run.system reg h).symm))
  obtain ⟨k, _, _, _, _, wl, wr, wpl, wpr, wsl, wsr, wvl, wvr, nk⟩ :=
    flag_stage_pair cl cr .compared cpl cpr same flagL flagR
      (boardL.of_system (fun reg h => (cl.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (cr.run.system reg h).trans (right.run.system reg h).symm))
  obtain ⟨z, doneL, doneR, outL, outR, rl, rr, rtl, rtr, finL, finR, frameL, frameR, nz, _, _⟩ :=
    work_return_pair wl wr savedL savedR wpl wpr wsl wsr same
      (boardL.of_system (fun reg h => (wl.run.system reg h).trans (left.run.system reg h).symm))
      (boardR.of_system (fun reg h => (wr.run.system reg h).trans (right.run.system reg h).symm))
  have finish {scope : BorrowScope} {root out : CPU} {ref : Result} {p : Prop} [Decidable p]
      (eq : ref = ⟨0, some (decide p)⟩) (status : Returned root out 0#64)
      (word : out.mem.read64 (root.reg 13#5) = if p then 1#64 else 0#64)
      (frame : ∀ q, scope.protected q → ¬(rootFrame root).Contains q → ¬(flagArea root).Contains q →
        out.mem.cells q = root.mem.cells q) : Outcome scope root out ref := by
    rw [eq]
    exact ⟨status, by simpa only [decide_eq_true_eq] using word,
      fun q held privateArea h => h.elim (fun malformed => by cases malformed) (frame q held privateArea)⟩
  refine ⟨e ++ f ++ g ++ h ++ i ++ j ++ k ++ z, doneL, doneR, outL, outR, ?_, ?_,
    finish specL rtl (finL.trans (wvl.trans cvl)) frameL, finish specR rtr (finR.trans (wvr.trans cvr)) frameR, ?_⟩
  · simpa only [List.append_assoc] using rl
  · simpa only [List.append_assoc] using rr
  · simp only [List.length_append]
    have mBound : PointMul.RISCV64.instructionBound = 1350773 := by decide
    have eBound : PointEncode.RISCV64.instructionBound ≤ 130000 := by decide
    rw [mBound] at nf
    omega

/-- The complete RV64 verifier runs with independent preserving schedules. -/
theorem equal {base scopeL scopeR s t text}
    (a : EntryInput base scopeL s text) (b : EntryInput base scopeR t text) (same : SamePublic a b)
    (envL : Environment scopeL) (envR : Environment scopeR) (tickL tickR : Nat)
    (m n : Machine) (boardL : ScalarBoard m) (boardR : ScalarBoard n)
    (stateL : StateAgrees m s) (stateR : StateAgrees n t) :
    PairedOutcome a b envL envR tickL tickR m n :=
  full_from_accepted accepted a b same envL envR tickL tickR m n boardL boardR stateL stateR

#print axioms equal

end Crypto.Ed25519.Verify.RISCV64
