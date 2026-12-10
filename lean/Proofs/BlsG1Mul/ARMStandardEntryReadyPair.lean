import Proofs.BlsG1Mul.ARMStandardEntryInitTrace
import Proofs.BlsG1Mul.ARMStandardInitialized
import Proofs.BlsG1Mul.ARMStandardBodyPair

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Imported (instructionObservation dataAccesses runDecoded)
open EthLib.Cryptography.Bls (Fp G1)

def entryReady (s : State) := counterSet (entryInitZ s)

structure EntryReadyOutcome (base : Word) (s : State) (p : G1 Fp) (k : Nat) : Prop where
  grants : EntryInitGrants s
  path : LinkedExecution base s (decodedEvents entryInitCode s ++ decodedEvents counterCode (entryInitZ s)) (entryReady s)
  stack : (entryReady s).sp = s.sp
  pc : (entryReady s).pc = base+136#64
  live : (entryReady s).status = .Running
  counter : (entryReady s).readReg64 .x21 = 255#64
  r19 : (entryReady s).readReg64 .x19 = s.readReg64 .x19
  r20 : (entryReady s).readReg64 .x20 = s.readReg64 .x20
  r22 : (entryReady s).readReg64 .x22 = s.readReg64 .x22
  work : Workspace (entryReady s)
  doubleCode : DoubleCode base (entryReady s)
  addCode : AddCode base (entryReady s)
  resources : SelectionResources (entryReady s)
  output : OutputResources base (entryReady s)
  value : pointValue (entryReady s).mem (entryReady s).sp = coordinates (G1.zero : G1 Fp)
  original : pointValue (entryReady s).mem ((entryReady s).readReg64 .x20) = coordinates p
  scalar : (readLimbs (entryReady s).mem ((entryReady s).readReg64 .x22)).value = k
  frame : ∀ a, ¬(activeStack s).Contains a → (entryReady s).mem.cells a = s.mem.cells a

theorem entry_ready {base : Word} {s : State} {p : G1 Fp} {k : Nat}
    (pc : s.pc = base+44#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (work : Workspace s) (doubleCode : DoubleCode base s)
    (addCode : AddCode base s) (res : SelectionResources s) (output : OutputResources base s)
    (original : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (scalar : (readLimbs s.mem (s.readReg64 .x22)).value = k) : EntryReadyOutcome base s p k := by
  have grants := entry_init_grants pc loaded live work addCode
  have pathI := entry_init_path pc loaded live grants
  obtain ⟨_,_,zero,stackI,pcI,liveI,regs,workI,addI,frameI⟩ := entry_infinity_ready pc loaded live work addCode
  let mid := entryInitZ s
  change mid.sp = s.sp at stackI
  have r19I : mid.readReg64 .x19 = s.readReg64 .x19 := regs.regs 19#5 (by decide)
  have r20I : mid.readReg64 .x20 = s.readReg64 .x20 := regs.regs 20#5 (by decide)
  have r22I : mid.readReg64 .x22 = s.readReg64 .x22 := regs.regs 22#5 (by decide)
  have outsideI (a : Word) (away : ¬(activeStack s).Contains a) : mid.mem.cells a = s.mem.cells a := by
    apply frameI a; intro hit; apply away; rw [acc_slice] at hit
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) a hit
  have doubleI := double_code_after pathI stackI outsideI doubleCode
  have resI := res.after pathI stackI r20I r22I
  have outputI := output.after pathI stackI r19I
  have originalI : pointValue mid.mem (mid.readReg64 .x20) = coordinates p := by
    rw [r20I,input_point_stable res outsideI]; exact original
  have scalarI : (readLimbs mid.mem (mid.readReg64 .x22)).value = k := by
    rw [r22I,input_scalar_stable res outsideI]; exact scalar
  let ready := counterSet mid
  have counter := counter_effect mid
  have pathC := counter_replay pcI (pathI.keeps_code loaded) liveI
  have nextPC : ready.pc = base+136#64 := by rw [counter.1,pcI,BitVec.add_assoc]; rfl
  have liveC : ready.status = .Running := counter.2.2.1.trans liveI
  have outsideC (a : Word) (_ : ¬(activeStack mid).Contains a) : ready.mem.cells a = mid.mem.cells a := by rw [counter.2.2.2.1]
  have stack : ready.sp = s.sp := counter.2.1.trans stackI
  have frame (a : Word) (away : ¬(activeStack s).Contains a) : ready.mem.cells a = s.mem.cells a := by
    exact (outsideC a (by simpa [activeStack,stackI] using away)).trans (outsideI a away)
  refine ⟨grants,pathI.append pathC,stack,nextPC,liveC,counter.2.2.2.2.1,
    counter.2.2.2.2.2.1.trans r19I,counter.2.2.2.2.2.2.1.trans r20I,
    counter.2.2.2.2.2.2.2.trans r22I,workI.after pathC counter.2.1,
    double_code_after pathC counter.2.1 outsideC doubleI,add_code_after pathC counter.2.1 outsideC addI,
    resI.after pathC counter.2.1 counter.2.2.2.2.2.2.1 counter.2.2.2.2.2.2.2,
    outputI.after pathC counter.2.1 counter.2.2.2.2.2.1,?_,?_,?_,frame⟩
  · change pointValue ready.mem ready.sp = _
    rw [counter.2.1,counter.2.2.2.1,stackI]; exact zero
  · change pointValue ready.mem (ready.readReg64 .x20) = _
    rw [counter.2.2.2.2.2.2.1,counter.2.2.2.1]; exact originalI
  · change (readLimbs ready.mem (ready.readReg64 .x22)).value = _
    rw [counter.2.2.2.2.2.2.2,counter.2.2.2.1]; exact scalarI

theorem counter_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents counterCode s = decodedEvents counterCode t := by
  simp (config := {decide := true}) [counterCode,decodedEvents,instructionObservation,dataAccesses,
    runDecoded,execInstWithSvc,execMoveWide,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,pc,stack]


def initializedSteps : Nat := entryInitCode.length + counterCode.length + bodySteps

theorem initialized_pair {base : Word} {s t : State} {p q : G1 Fp} {k l : Nat}
    (pcS : s.pc = base+44#64) (pcT : t.pc = base+44#64)
    (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (point : s.readReg64 .x20 = t.readReg64 .x20) (scalar : s.readReg64 .x22 = t.readReg64 .x22)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (workS : Workspace s) (workT : Workspace t) (doubleS : DoubleCode base s) (doubleT : DoubleCode base t)
    (addS : AddCode base s) (addT : AddCode base t) (resS : SelectionResources s) (resT : SelectionResources t)
    (outS : OutputResources base s) (outT : OutputResources base t)
    (originalS : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (originalT : pointValue t.mem (t.readReg64 .x20) = coordinates q)
    (keyS : (readLimbs s.mem (s.readReg64 .x22)).value = k)
    (keyT : (readLimbs t.mem (t.readReg64 .x22)).value = l) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = initializedSteps ∧
      BodyOutcome base s a p k ∧ BodyOutcome base t b q l := by
  have es := entry_ready pcS loadedS liveS workS doubleS addS resS outS originalS keyS
  have et := entry_ready pcT loadedT liveT workT doubleT addT resT outT originalT keyT
  have initTrace := entry_init_public (pcS.trans pcT.symm) stack es.grants et.grants
  obtain ⟨_,_,_,spS,ipS,_,_,_,_,_⟩ := entry_infinity_ready pcS loadedS liveS workS addS
  obtain ⟨_,_,_,spT,ipT,_,_,_,_,_⟩ := entry_infinity_ready pcT loadedT liveT workT addT
  have counterTrace := counter_public (ipS.trans ipT.symm) (spS.trans (stack.trans spT.symm))
  obtain ⟨a,b,ev,pathA,pathB,count,ba,bb⟩ := body_pair es.pc et.pc (es.stack.trans (stack.trans et.stack.symm))
    (es.r19.trans (output.trans et.r19.symm)) (es.r20.trans (point.trans et.r20.symm))
    (es.r22.trans (scalar.trans et.r22.symm)) (es.path.keeps_code loadedS) (et.path.keeps_code loadedT)
    es.live et.live es.counter et.counter es.work et.work es.doubleCode et.doubleCode es.addCode et.addCode
    es.resources et.resources es.output et.output es.value et.value es.original et.original es.scalar et.scalar
  have frameA (v : Word) (awayStack : ¬(activeStack s).Contains v) (awayOut : ¬(outputRegion s).Contains v) :
      a.mem.cells v = s.mem.cells v := by
    have region : activeStack (entryReady s) = activeStack s := by simp [activeStack,es.stack]
    have target : outputRegion (entryReady s) = outputRegion s := by simp [outputRegion,es.r19]
    exact (ba.frame v (by rwa [region]) (by rwa [target])).trans (es.frame v awayStack)
  have frameB (v : Word) (awayStack : ¬(activeStack t).Contains v) (awayOut : ¬(outputRegion t).Contains v) :
      b.mem.cells v = t.mem.cells v := by
    have region : activeStack (entryReady t) = activeStack t := by simp [activeStack,et.stack]
    have target : outputRegion (entryReady t) = outputRegion t := by simp [outputRegion,et.r19]
    exact (bb.frame v (by rwa [region]) (by rwa [target])).trans (et.frame v awayStack)
  refine ⟨a,b,(decodedEvents entryInitCode s ++ decodedEvents counterCode (entryInitZ s)) ++ ev,
    es.path.append pathA,?_,?_,?_,?_⟩
  · rw [initTrace,counterTrace]; exact et.path.append pathB
  · simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length, count, initializedSteps]
  · exact ⟨by have v := ba.value; rw [es.r19] at v; exact v,ba.stack.trans es.stack,ba.pc,ba.live,
      ba.r19.trans es.r19,ba.r20.trans es.r20,ba.r22.trans es.r22,frameA⟩
  · exact ⟨by have v := bb.value; rw [et.r19] at v; exact v,bb.stack.trans et.stack,bb.pc,bb.live,
      bb.r19.trans et.r19,bb.r20.trans et.r20,bb.r22.trans et.r22,frameB⟩

#print axioms initialized_pair

#print axioms entry_ready
#print axioms counter_public
end Crypto.BlsG1Mul.ARM64.Standard
