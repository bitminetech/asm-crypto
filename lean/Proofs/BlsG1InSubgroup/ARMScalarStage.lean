import Proofs.BlsG1InSubgroup.ARMScalarRun
import Proofs.BlsG1InSubgroup.ARMWrapperRegions

set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.BlsG1Double (decode onCurve readPoint)
open Crypto.BlsG1Mul.ARM64.Standard (SamePublic inputPoint stepsBound outerStack entryOutput)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open EthLib.Cryptography.Bls (G1 blsX)

theorem scalar_code_preserves {again : Bool} {s : State} (i : Fin 3) :
    (enterScalar again s).readReg64 (.gpr (BitVec.ofNat 5 (19 + (i.val : Nat)))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + (i.val : Nat)))) := by
  simp only [enterScalar, scalarCall, Crypto.Poly1305.ARM64.call_state]
  have stable := Crypto.AES128CTR.ARM64.decoded_register_frame
    (fun r => decide (19 ≤ r ∧ r ≤ 21)) (scalarArgs again (scalarCallSite again)) s
    (by cases again <;> decide +kernel)
  have bound : 19 + (i.val : Nat) < 32 := by have := i.isLt; omega
  have good : decide (19 ≤ BitVec.ofNat 5 (19 + (i.val : Nat)) ∧ BitVec.ofNat 5 (19 + (i.val : Nat)) ≤ 21) = true := by
    rw [decide_eq_true_eq]
    simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    change 19 ≤ 19 + i.val ∧ 19 + i.val ≤ 21
    have := i.isLt
    omega
  change ((prepareScalar again s).writeReg64 .lr _).readReg64 (.gpr _) = _
  have r : BitVec.ofNat 5 (19 + (i.val : Nat)) ≠ 30#5 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at this
    have := i.isLt
    omega
  simp [State.readReg64, State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.lr, r]
  simpa only [prepareScalar, State.readReg64, State.readReg, Arm64.RegFile.read, beq_iff_eq] using stable.regs _ good

theorem scalar_entry_public {again : Bool} {base : Word} {s t : State}
    (a : ScalarEntered again base s (enterScalar again s))
    (b : ScalarEntered again base t (enterScalar again t))
    (sp : s.sp = t.sp) (source : s.readReg64 .x19 = t.readReg64 .x19) :
    SamePublic (enterScalar again s) (enterScalar again t) := by
  refine ⟨a.sp.trans (sp.trans b.sp.symm), ?_, ?_, a.scalar.trans b.scalar.symm, a.lr.trans b.lr.symm⟩
  · rw [a.dst, b.dst, sp]
  · rw [a.src, b.src, sp, source]

structure ScalarStageFacts (again : Bool) (base : Word) (initial s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (scalarCallSite again + 4)
  sp : t.sp = s.sp
  live : t.status = .Running
  status : t.readReg64 .x0 = 0
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  infinity : t.readReg64 .x21 = s.readReg64 .x21
  represent : G1.projectiveEq
    (decode (readPoint t.mem (s.sp + (if again then 0 else 144))))
    (G1.mulNat (decode (readPoint s.mem (if again then s.sp + 144 else s.readReg64 .x19))) blsX) = true
  valid : BlsG1Neg.Valid (readPoint t.mem (s.sp + (if again then 0 else 144)))
  curve : onCurve (decode (readPoint t.mem (s.sp + (if again then 0 else 144))))
  frame : ∀ byte, ¬ (workingStack initial).Contains byte → t.mem.cells byte = s.mem.cells byte

theorem scalar_stage_facts {again : Bool} {base : Word} {initial s t : State}
    (entry : ScalarEntered again base s (enterScalar again s))
    (position : s.sp = initial.sp - 432#64) (validStack : (fullStack initial).Valid)
    (result : ScalarResult (enterScalar again s) t) :
    ScalarStageFacts again base initial s t := by
  obtain ⟨stackPlace, outputPlace, _⟩ := scalar_placement position entry
  have inputKeep : t.readReg64 .x19 = s.readReg64 .x19 :=
    (result.returnFacts.saved 2).trans (scalar_code_preserves (again := again) (s := s) 0)
  have outputKeep : t.readReg64 .x20 = s.readReg64 .x20 :=
    (result.returnFacts.saved 3).trans (scalar_code_preserves (again := again) (s := s) 1)
  have infKeep : t.readReg64 .x21 = s.readReg64 .x21 :=
    (result.returnFacts.saved 4).trans (scalar_code_preserves (again := again) (s := s) 2)
  refine ⟨result.returnFacts.returns.trans entry.lr, result.returnFacts.stack.trans entry.sp, result.returnFacts.live,
    result.status, inputKeep, outputKeep, infKeep, ?_, ?_, ?_, ?_⟩
  · have represent := result.represent
    rwa [inputPoint, entry.src, entry.dst, entry.mem] at represent
  · have valid := result.valid
    rwa [entry.dst] at valid
  · have curve := result.curve
    rwa [entry.dst] at curve
  · intro byte outside
    have stackAway : ¬ (outerStack (enterScalar again s)).Contains byte := by
      rw [stackPlace, ← slice_working]
      exact fun hit => outside (slice_inside _ _ _ (working_valid validStack)
        (by change 1952 ≤ 2288; decide) (by decide) byte hit)
    have outputAway : ¬ (entryOutput (enterScalar again s)).Contains byte := by
      rw [outputPlace, ← slice_working]
      cases again
      · exact fun hit => outside (slice_inside _ _ _ (working_valid validStack)
          (by change 2240 ≤ 2288; decide) (by decide) byte hit)
      · exact fun hit => outside (slice_inside _ _ _ (working_valid validStack)
          (by change 2096 ≤ 2288; decide) (by decide) byte hit)
    rw [result.frame byte stackAway outputAway, entry.mem]

theorem scalar_stage_paired {again : Bool} {base : Word} {initialS initialT s t : State}
    (siteS : s.pc = base + BitVec.ofNat 64 (scalarCallSite again - 12))
    (siteT : t.pc = base + BitVec.ofNat 64 (scalarCallSite again - 12))
    (loadedS : (wrapperImageAt base .wrapper).CodeLoaded s.mem)
    (loadedT : (wrapperImageAt base .wrapper).CodeLoaded t.mem)
    (callS : ScalarInvocation base (enterScalar again s))
    (callT : ScalarInvocation base (enterScalar again t))
    (positionS : s.sp = initialS.sp - 432#64) (positionT : t.sp = initialT.sp - 432#64)
    (stackS : (fullStack initialS).Valid) (stackT : (fullStack initialT).Valid)
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19) :
    ∃ outS outT events, events.length = 4 + stepsBound ∧
      LinkedExecution (wrapperImageAt base) s events outS ∧
      LinkedExecution (wrapperImageAt base) t events outT ∧
      ScalarStageFacts again base initialS s outS ∧ ScalarStageFacts again base initialT t outT := by
  have liveS : s.status = .Running := (entered_scalar siteS).status.symm.trans callS.live
  have liveT : t.status = .Running := (entered_scalar siteT).status.symm.trans callT.live
  obtain ⟨transferEvents, beforeS, beforeT, factsS, factsT, prefixLength⟩ :=
    paired_scalar_transfer siteS siteT loadedS loadedT liveS liveT sp src
  obtain ⟨outS, outT, suffix, suffixLength, endS, endT, resultS, resultT⟩ :=
    scalar_pair callS callT (scalar_entry_public factsS factsT sp src)
  exact ⟨outS, outT, transferEvents ++ suffix, by rw [List.length_append, prefixLength, suffixLength],
    beforeS.append endS, beforeT.append endT,
    scalar_stage_facts factsS positionS stackS resultS, scalar_stage_facts factsT positionT stackT resultT⟩

end Crypto.BlsG1InSubgroup.ARM64
