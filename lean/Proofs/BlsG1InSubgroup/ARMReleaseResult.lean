import Proofs.BlsG1InSubgroup.ARMWrapperFramePublic
import Proofs.BlsG1InSubgroup.ARMComparePaired
import Proofs.ARM64.ImportedZeroPad

set_option maxRecDepth 19000
set_option maxHeartbeats 13000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate (slice_inside slice_valid)
open Crypto.BlsG1Add.ARM64 (boolWord)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords writeWords_word decodedEvents)
open EthLib.Cryptography.Bls (Fp G1)
open Crypto.BlsG1Double (decode readPoint)

def inputPoint (s : State) : G1 Fp := decode (readPoint s.mem (s.readReg64 .x0))

structure SerialResult (initial out : State) : Prop where
  reply : out.mem.read64 (initial.readReg64 .x1) = boolWord (G1.inSubgroup (inputPoint initial))
  status : out.readReg64 .x0 = 0#64
  pc : out.pc = initial.readReg64 .lr
  stack : out.sp = initial.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(fullStack initial).Contains p → ¬(resultRegion initial).Contains p →
    out.mem.cells p = initial.mem.cells p

private theorem result_written (m : Arm64.Memory) (base value : Word) :
    (m.write64 base value).read64 base = value := by
  have same : base+BitVec.ofNat 64 (8*0) = base := BitVec.add_zero _
  have h := writeWords_word m base (fun _ => value) 1 0 (by decide) (by decide)
  change (m.write64 (base+BitVec.ofNat 64 (8*0)) value).read64 (base+BitVec.ofNat 64 (8*0)) = value at h
  rw [same] at h
  exact h

structure WrapperReleaseFacts (s written : State) : Prop where
  frame : written.sp = s.sp-432#64
  aligned : written.spAligned = true
  readable : ∀ i : Fin 12, written.mem.canRead (written.sp+336#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true
  savedLink : written.mem.read64 (written.sp+344#64) = s.readReg64 .lr

structure ProtectedReturn (base : Word) (s ready : State) : Prop where
  stackValid : (fullStack s).Valid
  resultValid : (resultRegion s).Valid
  resultStack : (resultRegion s).Disjoint (fullStack s)
  stackRead : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  positioned : ready.sp = s.sp - 432#64
  resultPointer : ready.readReg64 .x20 = s.readReg64 .x1
  aligned : ready.spAligned = true
  code : (wrapperImageAt base .wrapper).CodeLoaded ready.mem
  saved : ∀ p, (savedStack s).Contains p → ready.mem.cells p = (frameMem s 96#64).cells p
  frame : ∀ p, ¬ (fullStack s).Contains p → ready.mem.cells p = s.mem.cells p

theorem serial_after_compare {base : Word} {s ready written : State} {q : G1 Fp}
    {events trace : List InstructionObservation} {prior : Arm64.Memory}
    (tested : ProtectedReturn base s ready)
    (throughComparison : LinkedExecution (wrapperImageAt base) s events written)
    (recited : LinkedExecution (wrapperImageAt base) ready trace written)
    (compared : ComparisonExit base s ready written prior (inputPoint s) q)
    (membership : comparison (inputPoint s) q = G1.inSubgroup (inputPoint s)) :
    ∃ out, LinkedExecution (wrapperImageAt base) written (decodedEvents wrapperRelease written) out ∧
      SerialResult s out ∧ WrapperReleaseFacts s written := by
  have resultValue : written.mem = prior.write64 (s.readReg64 .x1) (boolWord (G1.inSubgroup (inputPoint s))) := by
    rw [compared.stored, tested.resultPointer, membership]
  have frameBase : written.sp = s.sp-432#64 := compared.sp.trans tested.positioned
  have savedValid : (savedStack s).Valid := by
    rw [saved_slice]
    exact slice_valid _ _ _ tested.stackValid (by change _ ≤ 2384; decide) (by decide)
  have discharge (p : Word) (held : (savedStack s).Contains p) : (fullStack s).Contains p := by
    rw [saved_slice] at held
    exact slice_inside _ _ _ tested.stackValid (by change _ ≤ 2384; decide) (by decide) p held
  have away := saved_away tested.stackValid
  have unchanged (p : Word) (held : (savedStack s).Contains p) :
      written.mem.cells p = (frameMem s 96#64).cells p := by
    rw [resultValue]
    have apart : ¬(resultRegion s).Contains p := fun hit => tested.resultStack p ⟨hit,discharge p held⟩
    have outsideWrite := write64_cells_outside prior (s.readReg64 .x1) p
      (boolWord (G1.inSubgroup (inputPoint s))) (caller_outside_delta _ tested.resultValid p apart)
    exact outsideWrite.trans ((compared.frame p (fun hit => away p ⟨hit,held⟩)).trans
      (tested.saved p held))
  have savedSlot (i : Fin 12) :
      written.sp+336#64+BitVec.ofNat 64 (8*(i.val : Nat)) =
      (savedStack s).base+BitVec.ofNat 64 (8*(i.val : Nat)) := by
    unfold savedStack
    rw [frameBase]
    bv_omega
  have readSlot (i : Fin 12) : written.mem.canRead (written.sp+336#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true := by
    rw [savedSlot i]
    apply path_read throughComparison
    exact caller_region_read _ _ savedValid (fun p h => tested.stackRead p (discharge p h)) _ _
      (by change _ ≤ 96; have := i.isLt; omega)
  have savedWords (i : Fin 12) :
      written.mem.read64 (written.sp+336#64+BitVec.ofNat 64 (8*(i.val : Nat))) =
        s.readReg64 (savedRegister i.val) := by
    rw [savedSlot i]
    have same : written.mem.read64 ((savedStack s).base+BitVec.ofNat 64 (8*(i.val : Nat))) =
        (frameMem s 96#64).read64 ((savedStack s).base+BitVec.ofNat 64 (8*(i.val : Nat))) := by
      apply read64_eq_of_cells
      intro j
      apply unchanged
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ savedValid _ (by change _ < 96; have := i.isLt; have := j.isLt; omega)
    exact same.trans (writeWords_word _ _ _ 12 i.val i.isLt (by decide))
  have aligned : written.spAligned = true := by
    change ((written.sp &&& 15#64) == 0#64) = true
    rw [compared.sp]
    exact tested.aligned
  obtain ⟨out,closed,exit⟩ := wrapper_release compared.pc
    (recited.keeps_code tested.code) compared.live aligned readSlot
  have savedLink : written.mem.read64 (written.sp+344#64) = s.readReg64 .lr := by
    have h := savedWords ⟨1,by decide⟩
    rw [BitVec.add_assoc] at h
    exact h
  refine ⟨out,closed,⟨?_,exit.status.trans compared.zero,exit.pc.trans savedLink,?_,exit.live,?_,?_⟩,
    ⟨frameBase,aligned,readSlot,savedLink⟩⟩
  · rw [exit.memory,resultValue]
    exact result_written _ _ _
  · rw [exit.stack,frameBase,BitVec.sub_add_cancel]
  · intro i
    exact (exit.saved i).trans (savedWords i)
  · intro p outside noResult
    have delta : 8 ≤ (p - s.readReg64 .x1).toNat := caller_outside_delta _ tested.resultValid p noResult
    rw [exit.memory,resultValue,write64_cells_outside prior _ _ _ delta]
    have inside : ¬ (workingStack s).Contains p := fun hit => outside (working_inside tested.stackValid p hit)
    exact (compared.frame p inside).trans (tested.frame p outside)

end Crypto.BlsG1InSubgroup.ARM64
