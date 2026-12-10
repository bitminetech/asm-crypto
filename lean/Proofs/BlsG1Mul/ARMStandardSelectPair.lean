import Proofs.BlsG1Mul.ARMStandardGroupPair
import Proofs.BlsG1Mul.ARMControlTrace
import Proofs.BlsG1Mul.ARMStandardSelectAdd

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Crypto.BlsG1Mul.ARM64 (chosen_public)
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open EthLib.Cryptography.Bls (Fp G1)

theorem select_events_length (s : State) (n : Nat) :
    (Crypto.BlsG1Mul.ARM64.selectEvents s n).length =
      n * Crypto.BlsG1Mul.ARM64.selectRoundCode.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Crypto.BlsG1Mul.ARM64.selectEvents, List.length_append,
      Crypto.HMACSHA256.ARM64.decodedEvents_length, ih, Nat.succ_mul]

def selectionSteps : Nat :=
  Crypto.BlsG1Mul.ARM64.examineBit.length + Crypto.BlsG1Mul.ARM64.setupCode.length +
    18 * Crypto.BlsG1Mul.ARM64.selectRoundCode.length

theorem chosen_events_length (s : State) :
    (Crypto.BlsG1Mul.ARM64.chosenEvents s).length = selectionSteps := by
  simp only [Crypto.BlsG1Mul.ARM64.chosenEvents, selectionSteps, List.length_append,
    Crypto.HMACSHA256.ARM64.decodedEvents_length, select_events_length]

structure SelectOutcome (base : Word) (s out : State) (i : Fin 256) (p acc : G1 Fp) : Prop where
  value : pointValue out.mem s.sp = coordinates (acc.add (if scalarBit s i then p else G1.zero))
  returned : Crypto.BlsG1Double.ARM64.ReturnFacts (Child.add.entered (chosen s)) out
  selection : Selection s (chosen s) i
  work : Workspace out
  doubleCode : DoubleCode base out
  addCode : AddCode base out
  frame : ∀ a, ¬(activeStack s).Contains a → out.mem.cells a = s.mem.cells a

theorem select_add_pair {base : Word} {s t : State} {p q accS accT : G1 Fp} (i : Fin 256)
    (pcS : s.pc = base+236#64) (pcT : t.pc = base+236#64)
    (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (point : s.readReg64 .x20 = t.readReg64 .x20) (scalar : s.readReg64 .x22 = t.readReg64 .x22)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (countS : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (countT : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (workS : Workspace s) (workT : Workspace t) (doubleS : DoubleCode base s) (doubleT : DoubleCode base t)
    (addS : AddCode base s) (addT : AddCode base t) (resS : SelectionResources s) (resT : SelectionResources t)
    (currentS : pointValue s.mem (s.sp+288#64) = coordinates accS) (currentT : pointValue t.mem (t.sp+288#64) = coordinates accT)
    (originalS : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (originalT : pointValue t.mem (t.readReg64 .x20) = coordinates q)
    (infS : pointValue s.mem (s.sp+144#64) = coordinates (G1.zero : G1 Fp))
    (infT : pointValue t.mem (t.sp+144#64) = coordinates (G1.zero : G1 Fp)) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = selectionSteps + (4 + BlsG1Add.Standard.ARM64.stepsBound) ∧
      SelectOutcome base s a i p accS ∧ SelectOutcome base t b i q accT := by
  obtain ⟨readS, accessS, apartS⟩ := selection_grants s i workS resS
  obtain ⟨readT, accessT, apartT⟩ := selection_grants t i workT resT
  obtain ⟨pathS,selS,accValueS,tempValueS,selectedS,workNextS,doubleNextS,addNextS,frameS⟩ :=
    chosen_ready i pcS loadedS liveS countS readS accessS apartS workS doubleS addS
  obtain ⟨pathT,selT,accValueT,tempValueT,selectedT,workNextT,doubleNextT,addNextT,frameT⟩ :=
    chosen_ready i pcT loadedT liveT countT readT accessT apartT workT doubleT addT
  have chosenTrace := chosen_public i readS readT accessS accessT (pcS.trans pcT.symm) stack scalar point countS countT liveS liveT
  have nextS : (chosen s).pc = base+292#64 := by rw [selS.pc,pcS,BitVec.add_assoc]; rfl
  have nextT : (chosen t).pc = base+292#64 := by rw [selT.pc,pcT,BitVec.add_assoc]; rfl
  have sp : (chosen s).sp = (chosen t).sp := selS.stack.trans (stack.trans selT.stack.symm)
  have out : (chosen s).readReg64 .x19 = (chosen t).readReg64 .x19 := selS.output.trans (output.trans selT.output.symm)
  have leftS : pointValue (chosen s).mem ((chosen s).sp+288#64) = coordinates accS := by rw [selS.stack,tempValueS]; exact currentS
  have leftT : pointValue (chosen t).mem ((chosen t).sp+288#64) = coordinates accT := by rw [selT.stack,tempValueT]; exact currentT
  have rightS : pointValue (chosen s).mem ((chosen s).sp+144#64) =
      coordinates (if scalarBit s i then p else G1.zero) := by
    rw [selS.stack,selectedS,originalS,infS]; cases scalarBit s i <;> rfl
  have rightT : pointValue (chosen t).mem ((chosen t).sp+144#64) =
      coordinates (if scalarBit t i then q else G1.zero) := by
    rw [selT.stack,selectedT,originalT,infT]; cases scalarBit t i <;> rfl
  obtain ⟨a,b,events,pathA,pathB,count,ra,rb,valA,valB⟩ := add_group_pair nextS nextT sp out
    (pathS.keeps_code loadedS) (pathT.keeps_code loadedT) (selS.status.trans liveS) (selT.status.trans liveT)
    doubleNextS doubleNextT addNextS addNextT workNextS workNextT leftS rightS leftT rightT
  have frameA (v : Word) (away : ¬(activeStack s).Contains v) : a.mem.cells v = s.mem.cells v := by
    have region : activeStack (chosen s) = activeStack s := by simp [activeStack,selS.stack]
    exact (ra.frame v (by rwa [region])).trans (frameS v away)
  have frameB (v : Word) (away : ¬(activeStack t).Contains v) : b.mem.cells v = t.mem.cells v := by
    have region : activeStack (chosen t) = activeStack t := by simp [activeStack,selT.stack]
    exact (rb.frame v (by rwa [region])).trans (frameT v away)
  refine ⟨a,b,chosenEvents s ++ events,pathS.append pathA,?_,?_,?_,?_⟩
  · rw [chosenTrace]; exact pathT.append pathB
  · simp only [List.length_append, chosen_events_length, count]
  · exact ⟨by simpa only [selS.stack] using valA,ra.returned,selS,ra.work,ra.doubleCode,ra.addCode,frameA⟩
  · exact ⟨by simpa only [selT.stack] using valB,rb.returned,selT,rb.work,rb.doubleCode,rb.addCode,frameB⟩

#print axioms select_add_pair
end Crypto.BlsG1Mul.ARM64.Standard
