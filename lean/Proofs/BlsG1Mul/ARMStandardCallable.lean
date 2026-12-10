import Proofs.BlsG1Mul.ARMStandardInitialized
import Proofs.BlsG1Mul.ARMStandardOuterGeometry
import Proofs.BlsG1Mul.ARMStandardReturnReplay

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem savedRegister read64_eq_of_cells writeWords_word)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

theorem callable_from_capture_resources {base : Word} {s : State} {p : G1 Fp} {k : Nat}
    (pc : s.pc = base) (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : s.spAligned = true) (outerValid : (outerStack s).Valid)
    (outerRead : ∀ a, (outerStack s).Contains a → s.mem.canRead a 1 = true)
    (outputAway : (outerStack s).Disjoint (pointRegion (s.readReg64 .x2)))
    (frameAligned : (s.sp-96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : _root_.Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true)
    (work : Workspace (captured s)) (doubleCode : DoubleCode base (captured s))
    (addCode : AddCode base (captured s)) (res : SelectionResources (captured s))
    (output : OutputResources base (captured s))
    (original : pointValue (captured s).mem ((captured s).readReg64 .x20) = coordinates p)
    (scalar : (readLimbs (captured s).mem ((captured s).readReg64 .x22)).value = k) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference k p) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts s out ∧ out.readReg64 .x0 = 0#64 ∧
      ∀ a, ¬(outerStack s).Contains a → ¬(pointRegion (s.readReg64 .x2)).Contains a → out.mem.cells a = s.mem.cells a := by
  let front := captured s
  have cap := capture_effect s aligned frameAligned writable
  have path := capture_replay pc loaded live aligned frameAligned writable
  have frontPC : front.pc = base+44#64 := by rw [cap.pc,pc]
  have frontLive : front.status = .Running := cap.live.trans live
  obtain ⟨raw,ev,pathRaw,valueRaw,rawStack,rawPC,rawLive,r19,r20,r22,frameRaw⟩ :=
    initialized_body frontPC (path.keeps_code loaded) frontLive work doubleCode addCode res output original scalar
  let mid := runDecoded zeroStatus raw
  have z := zero_status_effect raw
  have zpath : LinkedExecution base raw (decodedEvents zeroStatus raw) mid :=
    fragment zero_status_code rawPC (pathRaw.keeps_code (path.keeps_code loaded)) (z.2.2.2.1.trans rawLive)
  have pathBody := pathRaw.append zpath
  have midStack : mid.sp = front.sp := z.2.1.trans rawStack
  have midPC : mid.pc = base+424#64 := by rw [z.2.2.2.2,rawPC,BitVec.add_assoc]; rfl
  have midLive : mid.status = .Running := z.2.2.2.1.trans rawLive
  have value : pointValue mid.mem (front.readReg64 .x19) = coordinates (Crypto.BlsG1Mul.reference k p) := by rw [z.2.2.1]; exact valueRaw
  have frame (a : Word) (away : ¬(activeStack front).Contains a) (dest : ¬(outputRegion front).Contains a) : mid.mem.cells a = front.mem.cells a := by rw [z.2.2.1]; exact frameRaw a away dest
  have stack : mid.sp = s.sp-528#64 := midStack.trans cap.stack
  have savedValid := saved_valid s outerValid
  have savedInside := saved_inside s outerValid
  have apart := active_saved_disjoint s front cap.stack outerValid
  have noSavedOutput (a : Word) (hit : (callerSaved s).Contains a) : ¬(outputRegion front).Contains a := by
    intro dest; apply outputAway a; constructor
    · exact savedInside a hit
    · change (pointRegion (front.readReg64 .x19)).Contains a at dest
      rwa [cap.result] at dest
  have held (a : Word) (hit : (callerSaved s).Contains a) : mid.mem.cells a = (frameMem s 96#64).cells a := by
    have away : ¬(activeStack front).Contains a := fun active => apart a ⟨active,hit⟩
    exact (frame a away (noSavedOutput a hit)).trans (congrArg (fun m => m.cells a) cap.memory)
  have reads (i : _root_.Fin 12) : mid.mem.canRead (mid.sp+432#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true := by
    have grant : s.mem.canRead ((callerSaved s).base+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true := by
      apply caller_region_read _ _ savedValid (fun a hit => outerRead a (savedInside a hit))
      change 8*(i.val : Nat)+8 ≤ 96
      have := i.isLt; omega
    have keep := (path.append pathBody).keeps_read _ 8 grant
    have address : mid.sp+432#64 = (callerSaved s).base := by change mid.sp+432#64 = s.sp-96#64; rw [stack]; bv_omega
    simpa only [address] using keep
  have saved (i : _root_.Fin 12) : mid.mem.read64 (mid.sp+432#64+BitVec.ofNat 64 (8*(i.val : Nat))) =
      s.readReg64 (savedRegister i.val) := by
    have address : mid.sp+432#64 = (callerSaved s).base := by change mid.sp+432#64 = s.sp-96#64; rw [stack]; bv_omega
    rw [address]
    apply Eq.trans (b := (frameMem s 96#64).read64 ((callerSaved s).base+BitVec.ofNat 64 (8*(i.val : Nat))))
    · apply read64_eq_of_cells; intro j; apply held
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ savedValid _ (by change 8*(i.val : Nat)+(j.val : Nat) < 96; have := i.isLt; have := j.isLt; omega)
    · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have alignedEnd : ((mid.sp+432#64) &&& 15#64 == 0#64) = true := by
    have address : mid.sp+432#64 = s.sp-96#64 := by rw [stack]; bv_omega
    rw [address,frameAligned]; rfl
  have returnPath := return_replay midPC ((path.append pathBody).keeps_code loaded) stack midLive alignedEnd reads saved
  have finalFacts := return_effect stack midLive alignedEnd reads saved
  have valueOut : pointValue (returned mid).mem (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference k p) := by
    rw [finalFacts.2,← cap.result]; exact value
  have outside (a : Word) (awayStack : ¬(outerStack s).Contains a)
      (awayOut : ¬(pointRegion (s.readReg64 .x2)).Contains a) : (returned mid).mem.cells a = s.mem.cells a := by
    rw [finalFacts.2]
    have awayActive : ¬(activeStack front).Contains a := by
      intro hit; apply awayStack
      rw [captured_active_slice s front cap.stack] at hit
      exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ outerValid (by change _ ≤ 1952; decide) (by decide) a hit
    have awayTarget : ¬(outputRegion front).Contains a := by
      change ¬(pointRegion (front.readReg64 .x19)).Contains a
      rw [show front.readReg64 .x19 = s.readReg64 .x2 from cap.result]
      exact awayOut
    rw [frame a awayActive awayTarget,cap.memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (caller_outside_delta _ savedValid a (fun hit => awayStack (savedInside a hit)))
  exact ⟨returned mid,(decodedEvents capture s++(ev++decodedEvents zeroStatus raw))++decodedEvents (callerLeave 432) mid,
    (path.append pathBody).append returnPath,valueOut,finalFacts.1, (return_status mid).trans z.1,outside⟩

#print axioms callable_from_capture_resources
end Crypto.BlsG1Mul.ARM64.Standard
