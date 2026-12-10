import Proofs.BlsG1Mul.ARMStandardFinishInitReady
import Proofs.BlsG1Mul.ARMStandardFinishPair

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (Fp G1)

structure FinishOutcome (base : Word) (s out : State) (acc : G1 Fp) : Prop where
  value : pointValue out.mem (s.readReg64 .x19) = coordinates (acc.add G1.zero)
  stack : out.sp = s.sp
  pc : out.pc = base+420#64
  live : out.status = .Running
  r19 : out.readReg64 .x19 = s.readReg64 .x19
  r20 : out.readReg64 .x20 = s.readReg64 .x20
  r21 : out.readReg64 .x21 = s.readReg64 .x21
  r22 : out.readReg64 .x22 = s.readReg64 .x22
  frame : ∀ a, ¬(activeStack s).Contains a → ¬(outputRegion s).Contains a → out.mem.cells a = s.mem.cells a

theorem finish_outcome {base : Word} {s out : State} {acc : G1 Fp} (work : Workspace s)
    (ini : FinishInitOutcome base s acc)
    (value : pointValue out.mem ((finishInitZ s).readReg64 .x19) = coordinates (acc.add G1.zero))
    (returned : Crypto.BlsG1Double.ARM64.ReturnFacts (Child.finish.entered (finishInitZ s)) out)
    (frame : ∀ a, ¬(addScope base (Child.finish.entered (finishInitZ s))).exclusive a →
      out.mem.cells a = (finishInitZ s).mem.cells a) : FinishOutcome base s out acc := by
  let mid := finishInitZ s
  have prep := Child.prepared .finish ini.pc
  have saved := child_return_saved .finish mid out returned
  have frameOut (a : Word) (awayStack : ¬(activeStack s).Contains a)
      (awayOut : ¬(outputRegion s).Contains a) : out.mem.cells a = s.mem.cells a := by
    apply (frame a ?_).trans (ini.frame a awayStack)
    intro hit; rcases hit with hit | hit
    · change (pointRegion ((Child.finish.entered mid).readReg64 .x2)).Contains a at hit
      rw [prep.result (by decide)] at hit
      simp only [if_true] at hit
      change (pointRegion (mid.readReg64 .x19)).Contains a at hit
      rw [ini.r19] at hit
      exact awayOut hit
    · change (BlsG1Add.ARM64.stackRegion (Child.finish.entered mid)).Contains a at hit
      rw [show BlsG1Add.ARM64.stackRegion (Child.finish.entered mid) = BlsG1Add.ARM64.stackRegion s by
        unfold BlsG1Add.ARM64.stackRegion; rw [prep.stack,ini.stack],child_add_stack] at hit
      exact awayStack (slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) a hit)
  refine ⟨?_,returned.stack.trans (prep.stack.trans ini.stack),returned.returns.trans prep.link,returned.live,
    saved.1.trans ini.r19,saved.2.1.trans ini.r20,saved.2.2.1.trans ini.r21,saved.2.2.2.trans ini.r22,frameOut⟩
  rwa [ini.r19] at value

theorem finish_pair {base : Word} {s t : State} {p q : G1 Fp}
    (pcS : s.pc = base+316#64) (pcT : t.pc = base+316#64) (stack : s.sp = t.sp)
    (output : s.readReg64 .x19 = t.readReg64 .x19)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (workS : Workspace s) (workT : Workspace t) (addS : AddCode base s) (addT : AddCode base t)
    (outS : OutputResources base s) (outT : OutputResources base t)
    (currentS : pointValue s.mem s.sp = coordinates p) (currentT : pointValue t.mem t.sp = coordinates q) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = finishInitCode.length + (4 + BlsG1Add.Standard.ARM64.stepsBound) ∧
      FinishOutcome base s a p ∧ FinishOutcome base t b q := by
  have iniS := finish_init_ready pcS loadedS liveS workS addS outS currentS
  have iniT := finish_init_ready pcT loadedT liveT workT addT outT currentT
  have trace := finish_init_public (pcS.trans pcT.symm) stack iniS.grants iniT.grants
  have sp := iniS.stack.trans (stack.trans iniT.stack.symm)
  have dst := iniS.r19.trans (output.trans iniT.r19.symm)
  obtain ⟨a,b,ev,pathA,pathB,count,valA,valB,retA,retB,frameA,frameB⟩ :=
    finish_group_pair iniS.pc iniT.pc sp dst (iniS.path.keeps_code loadedS) (iniT.path.keeps_code loadedT)
      iniS.live iniT.live iniS.addCode iniT.addCode iniS.work iniT.work iniS.output iniT.output
      iniS.value iniS.infinity iniT.value iniT.infinity
  refine ⟨a,b,decodedEvents finishInitCode s ++ ev,iniS.path.append pathA,?_,?_,
    finish_outcome workS iniS valA retA frameA,finish_outcome workT iniT valB retB frameB⟩
  · rw [trace]; exact iniT.path.append pathB
  · simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length, count]

#print axioms finish_pair
end Crypto.BlsG1Mul.ARM64.Standard
