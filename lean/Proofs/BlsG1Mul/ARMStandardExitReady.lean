import Proofs.BlsG1Mul.ARMStandardBoundaryTrace
import Proofs.BlsG1Mul.ARMStandardCallable

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem savedRegister read64_eq_of_cells writeWords_word)
open Crypto.Poly1305.ARM64 (callerLeave)
open EthLib.Cryptography.Bls (Fp G1)

structure ExitBody (base : Word) (s out : State) (p : G1 Fp) (k : Nat) : Prop where
  value : pointValue out.mem (s.readReg64 .x19) = coordinates (Crypto.BlsG1Mul.reference k p)
  stack : out.sp = s.sp
  pc : out.pc = base+424#64
  live : out.status = .Running
  frame : ∀ a, ¬(activeStack s).Contains a → ¬(outputRegion s).Contains a → out.mem.cells a = s.mem.cells a

theorem exit_body {base : Word} {s out : State} {p : G1 Fp} {k : Nat}
    (loaded : (program base).CodeLoaded out.mem) (b : BodyOutcome base s out p k) :
    LinkedExecution base out (decodedEvents zeroStatus out) (runDecoded zeroStatus out) ∧
    ExitBody base s (runDecoded zeroStatus out) p k ∧
    (runDecoded zeroStatus out).readReg64 .x0 = 0#64 := by
  have z := zero_status_effect out
  have path := fragment zero_status_code b.pc loaded (z.2.2.2.1.trans b.live)
  refine ⟨path,⟨?_,z.2.1.trans b.stack,?_,z.2.2.2.1.trans b.live,?_⟩,z.1⟩
  · rw [z.2.2.1]; exact b.value
  · rw [z.2.2.2.2,b.pc,BitVec.add_assoc]; rfl
  · intro a hs ho; rw [z.2.2.1]; exact b.frame a hs ho

structure ExitReady (base : Word) (s mid : State) (p : G1 Fp) (k : Nat) : Prop where
  path : LinkedExecution base mid (decodedEvents (callerLeave 432) mid) (returned mid)
  aligned : ((mid.sp+432#64) &&& 15#64 == 0#64) = true
  reads : ∀ i : Fin 12, mid.mem.canRead (mid.sp+432#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true
  saved : ∀ i : Fin 12, mid.mem.read64 (mid.sp+432#64+BitVec.ofNat 64 (8 * (i.val : Nat))) =
    s.readReg64 (savedRegister i.val)
  stack : mid.sp = s.sp-528#64
  value : pointValue (returned mid).mem (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference k p)
  facts : Crypto.BlsG1Double.ARM64.ReturnFacts s (returned mid)
  frame : ∀ a, ¬(outerStack s).Contains a → ¬(pointRegion (s.readReg64 .x2)).Contains a → (returned mid).mem.cells a = s.mem.cells a

theorem exit_ready {base : Word} {s mid : State} {p : G1 Fp} {k : Nat}
    {evCap evBody : List InstructionObservation}
    (cap : Capture s (captured s)) (path : LinkedExecution base s evCap (captured s))
    (pathBody : LinkedExecution base (captured s) evBody mid)
    (loaded : (program base).CodeLoaded s.mem) (outerValid : (outerStack s).Valid)
    (outerRead : ∀ a, (outerStack s).Contains a → s.mem.canRead a 1 = true)
    (outputAway : (outerStack s).Disjoint (pointRegion (s.readReg64 .x2)))
    (frameAligned : (s.sp-96#64) &&& 15#64 = 0#64)
    (body : ExitBody base (captured s) mid p k) : ExitReady base s mid p k := by
  let front := captured s
  have stack : mid.sp = s.sp-528#64 := body.stack.trans cap.stack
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
    exact (body.frame a away (noSavedOutput a hit)).trans (congrArg (fun m => m.cells a) cap.memory)
  have reads (i : Fin 12) : mid.mem.canRead (mid.sp+432#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    have grant : s.mem.canRead ((callerSaved s).base+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
      apply caller_region_read _ _ savedValid (fun a hit => outerRead a (savedInside a hit))
      change 8 * (i.val : Nat)+8 ≤ 96
      have := i.isLt; omega
    have keep := (path.append pathBody).keeps_read _ 8 grant
    have address : mid.sp+432#64 = (callerSaved s).base := by change mid.sp+432#64 = s.sp-96#64; rw [stack]; bv_omega
    simpa only [address] using keep
  have saved (i : Fin 12) : mid.mem.read64 (mid.sp+432#64+BitVec.ofNat 64 (8 * (i.val : Nat))) =
      s.readReg64 (savedRegister i.val) := by
    have address : mid.sp+432#64 = (callerSaved s).base := by change mid.sp+432#64 = s.sp-96#64; rw [stack]; bv_omega
    rw [address]
    apply Eq.trans (b := (frameMem s 96#64).read64 ((callerSaved s).base+BitVec.ofNat 64 (8 * (i.val : Nat))))
    · apply read64_eq_of_cells; intro j; apply held
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ savedValid _ (by change 8 * (i.val : Nat)+(j.val : Nat) < 96; have := i.isLt; have := j.isLt; omega)
    · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have alignedEnd : ((mid.sp+432#64) &&& 15#64 == 0#64) = true := by
    have address : mid.sp+432#64 = s.sp-96#64 := by rw [stack]; bv_omega
    rw [address,frameAligned]; rfl
  have retPath := return_replay body.pc ((path.append pathBody).keeps_code loaded) stack body.live alignedEnd reads saved
  have facts := return_effect stack body.live alignedEnd reads saved
  have value : pointValue (returned mid).mem (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference k p) := by
    rw [facts.2,← cap.result]; exact body.value
  have outside (a : Word) (awayStack : ¬(outerStack s).Contains a)
      (awayOut : ¬(pointRegion (s.readReg64 .x2)).Contains a) : (returned mid).mem.cells a = s.mem.cells a := by
    rw [facts.2]
    have awayActive : ¬(activeStack front).Contains a := by
      intro hit; apply awayStack
      rw [captured_active_slice s front cap.stack] at hit
      exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ outerValid (by change _ ≤ 1952; decide) (by decide) a hit
    have awayTarget : ¬(outputRegion front).Contains a := by
      change ¬(pointRegion (front.readReg64 .x19)).Contains a
      rw [show front.readReg64 .x19 = s.readReg64 .x2 from cap.result]
      exact awayOut
    rw [body.frame a awayActive awayTarget,cap.memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (caller_outside_delta _ savedValid a (fun hit => awayStack (savedInside a hit)))
  exact ⟨retPath,alignedEnd,reads,saved,stack,value,facts.1,outside⟩

#print axioms exit_ready
end Crypto.BlsG1Mul.ARM64.Standard
