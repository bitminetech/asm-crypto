import Proofs.BlsG1Mul.ARMStandardLoopPair
import Proofs.BlsG1Mul.ARMStandardFinishComposedPair

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

def bodySteps : Nat :=
  256 * roundSteps + (finishInitCode.length + (4 + BlsG1Add.Standard.ARM64.stepsBound))

structure BodyOutcome (base : Word) (s out : State) (p : G1 Fp) (k : Nat) : Prop where
  value : pointValue out.mem (s.readReg64 .x19) = coordinates (Crypto.BlsG1Mul.reference k p)
  stack : out.sp = s.sp
  pc : out.pc = base+420#64
  live : out.status = .Running
  r19 : out.readReg64 .x19 = s.readReg64 .x19
  r20 : out.readReg64 .x20 = s.readReg64 .x20
  r22 : out.readReg64 .x22 = s.readReg64 .x22
  frame : ∀ a, ¬(activeStack s).Contains a → ¬(outputRegion s).Contains a → out.mem.cells a = s.mem.cells a

theorem body_pair {base : Word} {s t : State} {p q : G1 Fp} {k l : Nat}
    (pcS : s.pc = base+136#64) (pcT : t.pc = base+136#64)
    (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (point : s.readReg64 .x20 = t.readReg64 .x20) (scalar : s.readReg64 .x22 = t.readReg64 .x22)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (countS : s.readReg64 .x21 = 255#64) (countT : t.readReg64 .x21 = 255#64)
    (workS : Workspace s) (workT : Workspace t) (doubleS : DoubleCode base s) (doubleT : DoubleCode base t)
    (addS : AddCode base s) (addT : AddCode base t) (resS : SelectionResources s) (resT : SelectionResources t)
    (outS : OutputResources base s) (outT : OutputResources base t)
    (currentS : pointValue s.mem s.sp = coordinates (G1.zero : G1 Fp))
    (currentT : pointValue t.mem t.sp = coordinates (G1.zero : G1 Fp))
    (originalS : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (originalT : pointValue t.mem (t.readReg64 .x20) = coordinates q)
    (keyS : (readLimbs s.mem (s.readReg64 .x22)).value = k)
    (keyT : (readLimbs t.mem (t.readReg64 .x22)).value = l) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = bodySteps ∧
      BodyOutcome base s a p k ∧ BodyOutcome base t b q l := by
  obtain ⟨a,b,ev,pathA,pathB,loopCount,la,lb⟩ := loop_pair 255 (by decide) pcS pcT stack output point scalar loadedS loadedT
    liveS liveT countS countT workS workT doubleS doubleT addS addT resS resT currentS currentT originalS originalT keyS keyT
  have valueA : pointValue a.mem a.sp = coordinates (Crypto.BlsG1Mul.run k p 256 G1.zero) := by rw [la.stack]; exact la.value
  have valueB : pointValue b.mem b.sp = coordinates (Crypto.BlsG1Mul.run l q 256 G1.zero) := by rw [lb.stack]; exact lb.value
  obtain ⟨x,y,tail,finishA,finishB,finishCount,fa,fb⟩ := finish_pair la.pc lb.pc (la.stack.trans (stack.trans lb.stack.symm))
    (la.r19.trans (output.trans lb.r19.symm)) (pathA.keeps_code loadedS) (pathB.keeps_code loadedT)
    la.live lb.live la.work lb.work la.addCode lb.addCode (outS.after pathA la.stack la.r19)
    (outT.after pathB lb.stack lb.r19) valueA valueB
  have frameA (v : Word) (awayStack : ¬(activeStack s).Contains v) (awayOut : ¬(outputRegion s).Contains v) :
      x.mem.cells v = s.mem.cells v := by
    have region : activeStack a = activeStack s := by simp [activeStack,la.stack]
    have target : outputRegion a = outputRegion s := by simp [outputRegion,la.r19]
    exact (fa.frame v (by rwa [region]) (by rwa [target])).trans (la.frame v awayStack)
  have frameB (v : Word) (awayStack : ¬(activeStack t).Contains v) (awayOut : ¬(outputRegion t).Contains v) :
      y.mem.cells v = t.mem.cells v := by
    have region : activeStack b = activeStack t := by simp [activeStack,lb.stack]
    have target : outputRegion b = outputRegion t := by simp [outputRegion,lb.r19]
    exact (fb.frame v (by rwa [region]) (by rwa [target])).trans (lb.frame v awayStack)
  refine ⟨x,y,ev++tail,pathA.append finishA,pathB.append finishB,?_,?_,?_⟩
  · simp only [List.length_append, loopCount, finishCount, bodySteps]
  · exact ⟨by have v := fa.value; rw [la.r19] at v; exact v,fa.stack.trans la.stack,fa.pc,fa.live,
      fa.r19.trans la.r19,fa.r20.trans la.r20,fa.r22.trans la.r22,frameA⟩
  · exact ⟨by have v := fb.value; rw [lb.r19] at v; exact v,fb.stack.trans lb.stack,fb.pc,fb.live,
      fb.r19.trans lb.r19,fb.r20.trans lb.r20,fb.r22.trans lb.r22,frameB⟩

#print axioms body_pair
end Crypto.BlsG1Mul.ARM64.Standard
