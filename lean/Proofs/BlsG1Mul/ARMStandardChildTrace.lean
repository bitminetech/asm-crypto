import Proofs.BlsG1Add.ARMStandardEqual
import Proofs.BlsG1Mul.ARMStandardFinishInvocation
import Proofs.BlsG1Mul.ARMStandardReturnReplay
import Proofs.BlsG1Mul.ARMStandardDoubleRound
import Proofs.BlsG1Mul.ARMStandardAddRound
import Proofs.BlsG1Double.ARMStandardTranscriptTrace
import Proofs.BlsG1Add.ARMStandardSerialTrace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.BlsFp12Mul.ARM64 (view view_reg)


theorem Child.events_public (c : Child) {s t : State}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) : c.events s = c.events t := by
  cases c <;> simp (config := {decide := true}) [Child.events, Child.args, Child.jump, Child.target,
    Child.callOffset, Crypto.BlsG1MulStandardImage.arm64DoubleDelta, Crypto.BlsG1MulStandardImage.arm64AddDelta,
    Crypto.HMACSHA256.ARM64.decodedEvents, Crypto.ARM64.Imported.instructionObservation,
    Crypto.ARM64.Imported.dataAccesses, Crypto.ARM64.Imported.runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, pc, stack,
    Crypto.ARM64.Imported.addWithCarry64_add, BitVec.add_assoc]

#print axioms Child.events_public

theorem double_child_public {base : Word} {s t a b : State}
    (left : Prepared .double base s a) (right : Prepared .double base t b) (stack : s.sp = t.sp)
    (x : BlsG1Double.Standard.ARM64.Invocation (doubleBase base)) (y : BlsG1Double.Standard.ARM64.Invocation (doubleBase base))
    (seenX : x.cpu = view (doubleScope base a) a) (seenY : y.cpu = view (doubleScope base b) b) :
    BlsG1Double.Standard.ARM64.SamePublic x.cpu y.cpu := by
  rw [seenX,seenY]
  constructor
  · simp (config := {decide := true}) only [view_reg,left.second,right.second,stack]
  · simp (config := {decide := true}) only [view_reg,left.first,right.first,stack]
  · change a.sp = b.sp; exact left.stack.trans (stack.trans right.stack.symm)
  · simpa only [view_reg] using left.link.trans right.link.symm

theorem add_child_public {base : Word} {s t a b : State} (c : Child)
    (valid : c = .add ∨ c = .finish)
    (left : Prepared c base s a) (right : Prepared c base t b)
    (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (x : BlsG1Add.Standard.ARM64.Invocation (addBase base)) (y : BlsG1Add.Standard.ARM64.Invocation (addBase base))
    (seenX : x.cpu = view (addScope base a) a) (seenY : y.cpu = view (addScope base b) b) :
    BlsG1Add.Standard.ARM64.SamePublic x.cpu y.cpu := by
  rcases valid with h | h <;> subst c
  all_goals rw [seenX,seenY]; constructor
  all_goals try (simp only [view_reg,left.first,right.first,stack])
  all_goals try (simp only [view_reg,left.second,right.second,stack])
  all_goals try (change a.sp = b.sp; exact left.stack.trans (stack.trans right.stack.symm))
  all_goals try (simpa only [view_reg] using left.link.trans right.link.symm)
  all_goals simp only [view_reg,left.result (by decide),right.result (by decide),stack,output]



theorem double_paired_paths {base : Word} {s t a b : State}
    (left : Prepared .double base s a) (right : Prepared .double base t b) (stack : s.sp = t.sp)
    (x : BlsG1Double.Standard.ARM64.Invocation (doubleBase base)) (y : BlsG1Double.Standard.ARM64.Invocation (doubleBase base))
    (seenX : x.cpu = view (doubleScope base a) a) (seenY : y.cpu = view (doubleScope base b) b) :
    ∃ outA outB smallA smallB events,
      LinkedExecution base a events outA ∧ LinkedExecution base b events outB ∧
      smallA = view (doubleScope base a) outA ∧ smallB = view (doubleScope base b) outB ∧
      BlsG1Double.Standard.ARM64.SerialResult x smallA ∧ BlsG1Double.Standard.ARM64.SerialResult y smallB ∧
      events.length = BlsG1Double.Standard.ARM64.stepsBound ∧
      (∀ p, ¬(doubleScope base a).exclusive p → outA.mem.cells p = a.mem.cells p) ∧
      (∀ p, ¬(doubleScope base b).exclusive p → outB.mem.cells p = b.mem.cells p) := by
  obtain ⟨outA, smallA, eventsA, pathA, viewA, traceA, resultA, frameA⟩ := double_view_serial a x seenX
  obtain ⟨outB, smallB, eventsB, pathB, viewB, traceB, resultB, frameB⟩ := double_view_serial b y seenY
  have same := double_child_public left right stack x y seenX seenY
  have events := BlsG1Double.Standard.ARM64.transcript_public x y same traceA traceB
  subst eventsB
  exact ⟨outA, outB, smallA, smallB, eventsA, pathA, pathB, viewA, viewB, resultA, resultB, BlsG1Double.Standard.ARM64.transcript_count traceA, frameA, frameB⟩

theorem add_paired_paths {base : Word} {s t a b : State} (c : Child)
    (valid : c = .add ∨ c = .finish)
    (left : Prepared c base s a) (right : Prepared c base t b)
    (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (x : BlsG1Add.Standard.ARM64.Invocation (addBase base)) (y : BlsG1Add.Standard.ARM64.Invocation (addBase base))
    (seenX : x.cpu = view (addScope base a) a) (seenY : y.cpu = view (addScope base b) b) :
    ∃ outA outB smallA smallB events,
      LinkedExecution base a events outA ∧ LinkedExecution base b events outB ∧
      smallA = view (addScope base a) outA ∧ smallB = view (addScope base b) outB ∧
      BlsG1Add.Standard.ARM64.SerialResult x smallA ∧ BlsG1Add.Standard.ARM64.SerialResult y smallB ∧
      events.length = BlsG1Add.Standard.ARM64.stepsBound ∧
      (∀ p, ¬(addScope base a).exclusive p → outA.mem.cells p = a.mem.cells p) ∧
      (∀ p, ¬(addScope base b).exclusive p → outB.mem.cells p = b.mem.cells p) := by
  obtain ⟨outA, smallA, eventsA, pathA, viewA, traceA, resultA, frameA⟩ := add_view_serial a x seenX
  obtain ⟨outB, smallB, eventsB, pathB, viewB, traceB, resultB, frameB⟩ := add_view_serial b y seenY
  have same := add_child_public c valid left right stack output x y seenX seenY
  have events := BlsG1Add.Standard.ARM64.serial_public x y same traceA traceB
  subst eventsB
  exact ⟨outA, outB, smallA, smallB, eventsA, pathA, pathB, viewA, viewB, resultA, resultB, BlsG1Add.Standard.ARM64.serial_count traceA, frameA, frameB⟩


theorem double_paired_calls {base : Word} {s t : State}
    (pcS : s.pc = base+136#64) (pcT : t.pc = base+136#64) (stack : s.sp = t.sp)
    (codeS : (program base).CodeLoaded s.mem) (codeT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (x : BlsG1Double.Standard.ARM64.Invocation (doubleBase base)) (y : BlsG1Double.Standard.ARM64.Invocation (doubleBase base))
    (seenX : x.cpu = view (doubleScope base (Child.double.entered s)) (Child.double.entered s))
    (seenY : y.cpu = view (doubleScope base (Child.double.entered t)) (Child.double.entered t)) :
    ∃ outA outB smallA smallB events,
      LinkedExecution base s events outA ∧ LinkedExecution base t events outB ∧
      smallA = view (doubleScope base (Child.double.entered s)) outA ∧
      smallB = view (doubleScope base (Child.double.entered t)) outB ∧
      BlsG1Double.Standard.ARM64.SerialResult x smallA ∧ BlsG1Double.Standard.ARM64.SerialResult y smallB ∧
      events.length = 3 + BlsG1Double.Standard.ARM64.stepsBound ∧
      (∀ p, ¬(doubleScope base (Child.double.entered s)).exclusive p → outA.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(doubleScope base (Child.double.entered t)).exclusive p → outB.mem.cells p = t.mem.cells p) := by
  have prepS := Child.prepared .double pcS
  have prepT := Child.prepared .double pcT
  obtain ⟨outA,outB,smallA,smallB,events,pathA,pathB,viewA,viewB,resultA,resultB,count,frameA,frameB⟩ :=
    double_paired_paths prepS prepT stack x y seenX seenY
  have callEvents := Child.events_public .double (pcS.trans pcT.symm) stack
  refine ⟨outA,outB,smallA,smallB,Child.double.events s ++ events,
    (Child.replay .double pcS codeS liveS).append pathA, ?_,viewA,viewB,resultA,resultB,?_,?_,?_⟩
  · rw [callEvents]; exact (Child.replay .double pcT codeT liveT).append pathB
  · simp [List.length_append, count, Child.events, Child.args, Crypto.HMACSHA256.ARM64.decodedEvents] <;> omega
  · intro p away; exact (frameA p away).trans (congrArg (fun m => m.cells p) prepS.memory)
  · intro p away; exact (frameB p away).trans (congrArg (fun m => m.cells p) prepT.memory)


theorem add_paired_calls {base : Word} {s t : State} (c : Child) (valid : c = .add ∨ c = .finish)
    (pcS : s.pc = base + BitVec.ofNat 64 c.argumentOffset)
    (pcT : t.pc = base + BitVec.ofNat 64 c.argumentOffset)
    (stack : s.sp = t.sp) (output : s.readReg64 .x19 = t.readReg64 .x19)
    (codeS : (program base).CodeLoaded s.mem) (codeT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (x : BlsG1Add.Standard.ARM64.Invocation (addBase base)) (y : BlsG1Add.Standard.ARM64.Invocation (addBase base))
    (seenX : x.cpu = view (addScope base (c.entered s)) (c.entered s))
    (seenY : y.cpu = view (addScope base (c.entered t)) (c.entered t)) :
    ∃ outA outB smallA smallB events,
      LinkedExecution base s events outA ∧ LinkedExecution base t events outB ∧
      smallA = view (addScope base (c.entered s)) outA ∧
      smallB = view (addScope base (c.entered t)) outB ∧
      BlsG1Add.Standard.ARM64.SerialResult x smallA ∧ BlsG1Add.Standard.ARM64.SerialResult y smallB ∧
      events.length = 4 + BlsG1Add.Standard.ARM64.stepsBound ∧
      (∀ p, ¬(addScope base (c.entered s)).exclusive p → outA.mem.cells p = s.mem.cells p) ∧
      (∀ p, ¬(addScope base (c.entered t)).exclusive p → outB.mem.cells p = t.mem.cells p) := by
  have prepS := Child.prepared c pcS
  have prepT := Child.prepared c pcT
  obtain ⟨outA,outB,smallA,smallB,events,pathA,pathB,viewA,viewB,resultA,resultB,count,frameA,frameB⟩ :=
    add_paired_paths c valid prepS prepT stack output x y seenX seenY
  have callEvents := Child.events_public c (pcS.trans pcT.symm) stack
  refine ⟨outA,outB,smallA,smallB,c.events s ++ events,
    (Child.replay c pcS codeS liveS).append pathA, ?_,viewA,viewB,resultA,resultB,?_,?_,?_⟩
  · rw [callEvents]; exact (Child.replay c pcT codeT liveT).append pathB
  · rcases valid with rfl | rfl <;> simp [List.length_append, count, Child.events, Child.args, Crypto.HMACSHA256.ARM64.decodedEvents] <;> omega
  · intro p away; exact (frameA p away).trans (congrArg (fun m => m.cells p) prepS.memory)
  · intro p away; exact (frameB p away).trans (congrArg (fun m => m.cells p) prepT.memory)

#print axioms add_paired_calls

#print axioms double_paired_calls

#print axioms double_paired_paths
#print axioms add_paired_paths

#print axioms double_child_public
#print axioms add_child_public
end Crypto.BlsG1Mul.ARM64.Standard
