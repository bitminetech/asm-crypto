import Proofs.BlsG1InSubgroup.ARMCompareEntry

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsG1Mul.ARM64.Standard (stepsBound)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open EthLib.Cryptography.Bls (Fp G1)

def reboundCount : Nat := 10 + 13 + 2 * (4 + stepsBound) + 13 + 4224 + wrapperRelease.length

theorem release_trace {base : Word} {s t a b : State}
    {asrc bsrc : State} {priorA priorB : Arm64.Memory} {qA qB : G1 Fp}
    (left : WrapperReleaseFacts s a) (right : WrapperReleaseFacts t b)
    (compA : ComparisonExit base s asrc a priorA (inputPoint s) qA)
    (compB : ComparisonExit base t bsrc b priorB (inputPoint t) qB)
    (sp : s.sp = t.sp) (ret : s.readReg64 .lr = t.readReg64 .lr) :
    decodedEvents wrapperRelease a = decodedEvents wrapperRelease b := by
  rw [wrapper_release_observations a left.aligned left.readable,
    wrapper_release_observations b right.aligned right.readable, compA.pc, compB.pc, left.savedLink, right.savedLink, left.frame, right.frame,
    sp, ret]

theorem rebound_serial {base : Word} {s t : State}
    (a : InitialResources base s) (b : InitialResources base t)
    (sp : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (output : s.readReg64 .x1 = t.readReg64 .x1) (ret : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ outS outT events, events.length = reboundCount ∧
      LinkedExecution (wrapperImageAt base) s events outS ∧
      LinkedExecution (wrapperImageAt base) t events outT ∧
      SerialResult s outS ∧ SerialResult t outT := by
  obtain ⟨first, capRunS, capRunT, firstCount, capS, capT, capFrameS, capFrameT⟩ :=
    capture_scalar_pair a b sp
  have pcS : (wrapperCaptured s).pc = base + 40#64 := by rw [capS.pc, a.pc]
  have pcT : (wrapperCaptured t).pc = base + 40#64 := by rw [capT.pc, b.pc]
  have capSp := capS.stack.trans ((congrArg (· - 432#64) sp).trans capT.stack.symm)
  have capIn := capS.input.trans (input.trans capT.input.symm)
  have preS : Reads (wrapperCaptured s).mem (Probe.input.address (wrapperCaptured s)) :=
    input_probe_read a.compare.memory capS.input
  have preT : Reads (wrapperCaptured t).mem (Probe.input.address (wrapperCaptured t)) :=
    input_probe_read b.compare.memory capT.input
  have pAddr : StartProbe.original.scan.address (wrapperCaptured s) =
      StartProbe.original.scan.address (wrapperCaptured t) :=
    congrArg (· + 96#64) capIn
  obtain ⟨pS, pT, pTrace, pCount, pRunS, pRunT, pFactsS, pFactsT⟩ :=
    probe_pair .original pcS pcT capFrameS.code capFrameT.code
      (capS.live.trans a.live) (capT.live.trans b.live) preS preT capSp pAddr
  obtain ⟨scalarS, planS, protS, pFlagS⟩ :=
    start_scalar_pair a a.compare a.scalar capFrameS pRunS pFactsS
  obtain ⟨scalarT, planT, protT, pFlagT⟩ :=
    start_scalar_pair b b.compare b.scalar capFrameT pRunT pFactsT
  have pSp := pFactsS.effect.sp.trans (capSp.trans pFactsT.effect.sp.symm)
  have pIn := pFactsS.input.trans (capIn.trans pFactsT.input.symm)
  obtain ⟨prodS, prodT, scalars, scalarCount, runScalarS, runScalarT, scalarFactsS, scalarFactsT⟩ :=
    scalar_twice_paired scalarS scalarT pSp pIn
  have prodPlanS := planS.keep runScalarS scalarFactsS.sp scalarFactsS.src scalarFactsS.frame
  have prodPlanT := planT.keep runScalarT scalarFactsT.sp scalarFactsT.src scalarFactsT.frame
  have prodSp := scalarFactsS.sp.trans (pSp.trans scalarFactsT.sp.symm)
  have qAddr : StartProbe.product.scan.address prodS = StartProbe.product.scan.address prodT :=
    congrArg (· + 96#64) prodSp
  have qReadS : Reads prodS.mem (Probe.product.address prodS) := plan_slot_read prodPlanS 96 (by decide)
  have qReadT : Reads prodT.mem (Probe.product.address prodT) := plan_slot_read prodPlanT 96 (by decide)
  obtain ⟨readyS, readyT, qTrace, qCount, qRunS, qRunT, qFactsS, qFactsT⟩ :=
    probe_pair .product scalarFactsS.pc scalarFactsT.pc prodPlanS.loaded prodPlanT.loaded
      scalarFactsS.live scalarFactsT.live qReadS qReadT prodSp qAddr
  have baseToPS := capRunS.append pRunS
  have baseToPT := capRunT.append pRunT
  have grantedS : pS.mem.canWrite (pS.readReg64 .x20) 8 = true := by
    rw [protS.resultPointer, path_write baseToPS]
    exact a.resultWrite
  have grantedT : pT.mem.canWrite (pT.readReg64 .x20) 8 = true := by
    rw [protT.resultPointer, path_write baseToPT]
    exact b.resultWrite
  have betaS : fieldValue pS.mem (betaLiteral base).base = BlsFp6Mul.fromFp G1.beta := by
    rw [pFactsS.effect.mem]
    exact a.beta
  have betaT : fieldValue pT.mem (betaLiteral base).base = BlsFp6Mul.fromFp G1.beta := by
    rw [pFactsT.effect.mem]
    exact b.beta
  obtain ⟨cmpEntryS, sealS, relationshipS⟩ :=
    prepare_comparison a planS protS betaS pFlagS runScalarS scalarFactsS qRunS qFactsS grantedS
  obtain ⟨cmpEntryT, sealT, relationshipT⟩ :=
    prepare_comparison b planT protT betaT pFlagT runScalarT scalarFactsT qRunT qFactsT grantedT
  have readySp := qFactsS.effect.sp.trans (prodSp.trans qFactsT.effect.sp.symm)
  have readyIn := cmpEntryS.ctx.source.trans (input.trans cmpEntryT.ctx.source.symm)
  have readyOut := sealS.resultPointer.trans (output.trans sealT.resultPointer.symm)
  obtain ⟨writtenS, writtenT, priorS, priorT, cmpTrace, cmpCount, cmpRunS, cmpRunT, cmpFactsS, cmpFactsT⟩ :=
    compare_paired cmpEntryS cmpEntryT readySp readyIn readyOut
  have throughS := ((baseToPS.append runScalarS).append qRunS).append cmpRunS
  have throughT := ((baseToPT.append runScalarT).append qRunT).append cmpRunT
  obtain ⟨outS, closedS, doneS, releaseS⟩ :=
    serial_after_compare sealS throughS cmpRunS cmpFactsS relationshipS
  obtain ⟨outT, closedT, doneT, releaseT⟩ :=
    serial_after_compare sealT throughT cmpRunT cmpFactsT relationshipT
  have last := release_trace releaseS releaseT cmpFactsS cmpFactsT sp ret
  refine ⟨outS, outT, _, ?_, throughS.append closedS, throughT.append (last ▸ closedT), doneS, doneT⟩
  simp only [reboundCount, List.length_append, firstCount, pCount, scalarCount, qCount, cmpCount,
    decodedEvents_length]

end Crypto.BlsG1InSubgroup.ARM64
