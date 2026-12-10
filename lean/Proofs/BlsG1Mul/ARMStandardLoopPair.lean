import Proofs.BlsG1Mul.ARMStandardRoundPair
import Proofs.BlsG1Mul.ARMStandardLoop

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

structure LoopOutcome (base : Word) (s out : State) (n : Nat) (p acc : G1 Fp) (k : Nat) : Prop where
  value : pointValue out.mem s.sp = coordinates (Crypto.BlsG1Mul.run k p (n+1) acc)
  stack : out.sp = s.sp
  pc : out.pc = base+316#64
  live : out.status = .Running
  r19 : out.readReg64 .x19 = s.readReg64 .x19
  r20 : out.readReg64 .x20 = s.readReg64 .x20
  r22 : out.readReg64 .x22 = s.readReg64 .x22
  work : Workspace out
  doubleCode : DoubleCode base out
  addCode : AddCode base out
  resources : SelectionResources out
  frame : ∀ a, ¬(activeStack s).Contains a → out.mem.cells a = s.mem.cells a

theorem loop_pair (n : Nat) (bound : n < 256) {base : Word} {s t : State} {p q accS accT : G1 Fp} {k l : Nat}
    (pcS : s.pc = base+136#64) (pcT : t.pc = base+136#64)
    (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (point : s.readReg64 .x20 = t.readReg64 .x20) (scalar : s.readReg64 .x22 = t.readReg64 .x22)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (countS : s.readReg64 .x21 = BitVec.ofNat 64 n) (countT : t.readReg64 .x21 = BitVec.ofNat 64 n)
    (workS : Workspace s) (workT : Workspace t) (doubleS : DoubleCode base s) (doubleT : DoubleCode base t)
    (addS : AddCode base s) (addT : AddCode base t) (resS : SelectionResources s) (resT : SelectionResources t)
    (currentS : pointValue s.mem s.sp = coordinates accS) (currentT : pointValue t.mem t.sp = coordinates accT)
    (originalS : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (originalT : pointValue t.mem (t.readReg64 .x20) = coordinates q)
    (keyS : (readLimbs s.mem (s.readReg64 .x22)).value = k)
    (keyT : (readLimbs t.mem (t.readReg64 .x22)).value = l) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = (n+1) * roundSteps ∧
      LoopOutcome base s a n p accS k ∧ LoopOutcome base t b n q accT l := by
  induction n generalizing s t accS accT with
  | zero =>
    let i : Fin 256 := ⟨0,by decide⟩
    obtain ⟨a,b,events,pathA,pathB,count,ra,rb⟩ := round_pair i pcS pcT stack output point scalar loadedS loadedT
      liveS liveT countS countT workS workT doubleS doubleT addS addT resS resT currentS currentT originalS originalT
    have bitS : scalarBit s i = k.testBit 0 := by simp [scalarBit,keyS,i]
    have bitT : scalarBit t i = l.testBit 0 := by simp [scalarBit,keyT,i]
    refine ⟨a,b,events,pathA,pathB,by simpa using count,?_,?_⟩
    · exact ⟨by simpa only [Crypto.BlsG1Mul.run,Crypto.BlsG1Mul.round,bitS] using ra.value,
        ra.stack,by simpa [i] using ra.pc,ra.live,ra.r19,ra.r20,ra.r22,ra.work,ra.doubleCode,ra.addCode,ra.resources,ra.frame⟩
    · exact ⟨by simpa only [Crypto.BlsG1Mul.run,Crypto.BlsG1Mul.round,bitT] using rb.value,
        rb.stack,by simpa [i] using rb.pc,rb.live,rb.r19,rb.r20,rb.r22,rb.work,rb.doubleCode,rb.addCode,rb.resources,rb.frame⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n+1,bound⟩
    obtain ⟨a,b,events,pathA,pathB,count,ra,rb⟩ := round_pair i pcS pcT stack output point scalar loadedS loadedT
      liveS liveT countS countT workS workT doubleS doubleT addS addT resS resT currentS currentT originalS originalT
    have bitS : scalarBit s i = k.testBit (n+1) := by simp [scalarBit,keyS,i]
    have bitT : scalarBit t i = l.testBit (n+1) := by simp [scalarBit,keyT,i]
    let nextAccS := Crypto.BlsG1Mul.round k (n+1) p accS
    let nextAccT := Crypto.BlsG1Mul.round l (n+1) q accT
    have nextValS : pointValue a.mem a.sp = coordinates nextAccS := by
      rw [ra.stack]; change pointValue a.mem s.sp = coordinates (accS.double.add (if k.testBit (n+1) then p else G1.zero)); rw [← bitS]; exact ra.value
    have nextValT : pointValue b.mem b.sp = coordinates nextAccT := by
      rw [rb.stack]; change pointValue b.mem t.sp = coordinates (accT.double.add (if l.testBit (n+1) then q else G1.zero)); rw [← bitT]; exact rb.value
    have nextPCs : a.pc = base+136#64 := by simpa [i] using ra.pc
    have nextPCt : b.pc = base+136#64 := by simpa [i] using rb.pc
    have nextCountS : a.readReg64 .x21 = BitVec.ofNat 64 n := by
      rw [ra.r21,countS]
      have : n < 256 := by omega
      bv_omega
    have nextCountT : b.readReg64 .x21 = BitVec.ofNat 64 n := by
      rw [rb.r21,countT]
      have : n < 256 := by omega
      bv_omega
    have nextOrigS : pointValue a.mem (a.readReg64 .x20) = coordinates p := by rw [ra.r20,input_point_stable resS ra.frame]; exact originalS
    have nextOrigT : pointValue b.mem (b.readReg64 .x20) = coordinates q := by rw [rb.r20,input_point_stable resT rb.frame]; exact originalT
    have nextKeyS : (readLimbs a.mem (a.readReg64 .x22)).value = k := by rw [ra.r22,input_scalar_stable resS ra.frame]; exact keyS
    have nextKeyT : (readLimbs b.mem (b.readReg64 .x22)).value = l := by rw [rb.r22,input_scalar_stable resT rb.frame]; exact keyT
    obtain ⟨outA,outB,tail,pathTailA,pathTailB,tailCount,la,lb⟩ := ih (by omega) nextPCs nextPCt
      (ra.stack.trans (stack.trans rb.stack.symm)) (ra.r19.trans (output.trans rb.r19.symm))
      (ra.r20.trans (point.trans rb.r20.symm)) (ra.r22.trans (scalar.trans rb.r22.symm))
      (pathA.keeps_code loadedS) (pathB.keeps_code loadedT) ra.live rb.live nextCountS nextCountT
      ra.work rb.work ra.doubleCode rb.doubleCode ra.addCode rb.addCode ra.resources rb.resources
      nextValS nextValT nextOrigS nextOrigT nextKeyS nextKeyT
    have frameA (v : Word) (away : ¬(activeStack s).Contains v) : outA.mem.cells v = s.mem.cells v := by
      have region : activeStack a = activeStack s := by simp [activeStack,ra.stack]
      exact (la.frame v (by rwa [region])).trans (ra.frame v away)
    have frameB (v : Word) (away : ¬(activeStack t).Contains v) : outB.mem.cells v = t.mem.cells v := by
      have region : activeStack b = activeStack t := by simp [activeStack,rb.stack]
      exact (lb.frame v (by rwa [region])).trans (rb.frame v away)
    refine ⟨outA,outB,events++tail,pathA.append pathTailA,pathB.append pathTailB,?_,?_,?_⟩
    · simp only [List.length_append, count, tailCount, Nat.add_mul, Nat.one_mul]; omega
    · exact ⟨by have v := la.value; rw [ra.stack] at v; exact v,la.stack.trans ra.stack,la.pc,la.live,
        la.r19.trans ra.r19,la.r20.trans ra.r20,la.r22.trans ra.r22,la.work,la.doubleCode,la.addCode,la.resources,frameA⟩
    · exact ⟨by have v := lb.value; rw [rb.stack] at v; exact v,lb.stack.trans rb.stack,lb.pc,lb.live,
        lb.r19.trans rb.r19,lb.r20.trans rb.r20,lb.r22.trans rb.r22,lb.work,lb.doubleCode,lb.addCode,lb.resources,frameB⟩

#print axioms loop_pair
end Crypto.BlsG1Mul.ARM64.Standard
