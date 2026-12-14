import Proofs.BlsG1AddAffine.RISCVTranscript

set_option autoImplicit false

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations_length)
open Crypto.BlsG1Add.Standard.RISCV64 (scanCode)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop loopObservations)

private theorem scan_count (compare : Bool) (s : CPU) (n : Nat) :
    (scanTrace compare s n).length = n*(scanCode compare).length := by
  induction n with
  | zero => simp [scanTrace]
  | succ k ih => simp only [scanTrace,List.length_append,observations_length,aesOps,List.length_map,ih,Nat.succ_mul]

private theorem test_count (test : Test) (s : CPU) :
    (test.trace s).length = test.setup.length+6*(scanCode test.compares).length+1 := by
  simp only [Test.trace,List.length_append,observations_length,scan_count,aesOps,List.length_map,List.length_singleton]

private theorem copy_loop_count (s : CPU) (n : Nat) :
    (loopObservations s n).length = n*copyLoop.length := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [loopObservations,List.length_append,observations_length,ih,Nat.succ_mul]

private theorem copy_count (site : CopySite) (s : CPU) :
    (copyTrace site s).length = site.setup.length+site.words*copyLoop.length := by
  simp only [copyTrace,List.length_append,observations_length,copy_loop_count,aesOps,List.length_map]

private theorem zero_loop_count (s : CPU) (n : Nat) :
    (zeroObservations s n).length = n*zeroCycle.length := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [zeroObservations,List.length_append,observations_length,aesOps,List.length_map,ih,Nat.succ_mul]

private theorem zero_count (s : CPU) :
    (zeroTrace s).length = zeroSetup.length+6*zeroCycle.length := by
  simp only [zeroTrace,List.length_append,observations_length,zero_loop_count,aesOps,List.length_map]

private def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,site) :: rest => (transfer stage site).length+(leafCode stage.operation).length+stageCount rest

private theorem stage_count {i s out : CPU} {plan : List (Stage × Nat)} {events : List (List Access)}
    (walk : StagesWalk i plan s events out) : events.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.length_append,siteEvents,observations_length,stageCount,ih]

def maxTail : Nat := stageCount genericSites + BlsG1Double.Standard.RISCV64.traceBound + 400

def traceBound : Nat := capture.length + 150 + stageCount projectionSites + maxTail + release.length

private theorem double_count {base : Addr} {c : Invocation base} {s : CPU} {events : List (List Access)}
    (trace : DoubleTrace c s events) : events.length = doubleCode.length + BlsG1Double.Standard.RISCV64.traceBound + 1 := by
  obtain ⟨_,_,_,_,_,_,_,ran,rfl⟩ := trace.fragments
  simp only [List.length_append,observations_length,aesOps,List.length_map,List.length_singleton,
    BlsG1Double.Standard.RISCV64.transcript_count ran]

private theorem after_x_count {base : Addr} {c : Invocation base} {s : CPU} {events : List (List Access)}
    (trace : AfterX c s events) : events.length ≤ maxTail := by
  cases trace with
  | generic _ work _ _ =>
    simp only [resultCopyTrace,List.length_append,stage_count work,observations_length,copy_loop_count,aesOps,List.length_map]
    have bound : resultCopySetup.length+18*copyLoop.length ≤ 400 := by decide +kernel
    unfold maxTail
    omega
  | doubles _ _ _ _ worked =>
    rw [List.length_append,test_count,double_count worked]
    have bound : Test.y.setup.length+6*(scanCode Test.y.compares).length+1+doubleCode.length+1 ≤ 400 := by decide +kernel
    unfold maxTail
    omega
  | inverse _ _ _ _ worked =>
    obtain ⟨_,_,_,rfl⟩ := worked.fragments
    simp only [List.length_append,test_count,copy_count,zero_count,observations_length,aesOps,List.length_map,List.length_singleton]
    have bound : Test.y.setup.length+6*(scanCode Test.y.compares).length+1+
      CopySite.inverseX.setup.length+CopySite.inverseX.words*copyLoop.length+
      CopySite.inverseY.setup.length+CopySite.inverseY.words*copyLoop.length+
      zeroSetup.length+6*zeroCycle.length+1 ≤ 400 := by decide +kernel
    unfold maxTail
    omega

theorem transcript_count {base : Addr} {c : Invocation base} {events : List (List Access)}
    (trace : Transcript c events) : events.length ≤ traceBound := by
  obtain ⟨before,_,body,_,_,rfl⟩ := trace.fragments
  obtain ⟨_,_,tail,rfl⟩ := body.fragments
  simp only [List.length_append,observations_length,test_count,aesOps,List.length_map]
  have tests : Test.infinity.setup.length+6*(scanCode Test.infinity.compares).length+1+
      Test.x.setup.length+6*(scanCode Test.x.compares).length+1 ≤ 150 := by decide +kernel
  cases tail with
  | affine _ _ emits =>
    obtain ⟨_,_,rfl⟩ := emits.fragments
    simp only [List.length_append,copy_count,observations_length,aesOps,List.length_map,List.length_singleton]
    have bound : CopySite.affineXY.setup.length+CopySite.affineXY.words*copyLoop.length+
      CopySite.affineZ.setup.length+CopySite.affineZ.words*copyLoop.length+1 ≤ 400 := by decide +kernel
    unfold traceBound maxTail
    omega
  | finite _ work _ emits =>
    simp only [List.length_append,stage_count work,test_count]
    have bound := after_x_count emits
    unfold traceBound
    omega

end Crypto.BlsG1AddAffine.RISCV64
