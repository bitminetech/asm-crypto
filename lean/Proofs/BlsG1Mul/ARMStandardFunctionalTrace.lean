import Proofs.BlsG1Mul.ARMStandardEntryPairResources
import Proofs.BlsG1Mul.ARMStandardExitReady

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointRegion pointValue coordinates readPoint decode)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (callerLeave)
open EthLib.Cryptography.Bls (Fp G1)

theorem zero_status_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents zeroStatus s = decodedEvents zeroStatus t := by
  simp (config := {decide := true}) [zeroStatus,decodedEvents,instructionObservation,dataAccesses,
    runDecoded,execInstWithSvc,execMoveWide,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,pc,stack]

structure SamePublic (s t : State) : Prop where
  stack : s.sp = t.sp
  output : s.readReg64 .x2 = t.readReg64 .x2
  point : s.readReg64 .x0 = t.readReg64 .x0
  scalar : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr

def stepsBound : Nat := capture.length + (initializedSteps + zeroStatus.length) + (callerLeave 432).length

theorem functional_trace {base : Word} {s t : State} (same : SamePublic s t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (alignS : s.spAligned = true) (alignT : t.spAligned = true)
    (memS : EntryMemory base s) (memT : EntryMemory base t) (codeS : EntryCode base s) (codeT : EntryCode base t)
    (canonicalS : BlsG1Neg.Valid (readPoint s.mem (s.readReg64 .x0)))
    (canonicalT : BlsG1Neg.Valid (readPoint t.mem (t.readReg64 .x0))) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = stepsBound ∧
      pointValue a.mem (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference (scalarValue s) (inputPoint s)) ∧
      pointValue b.mem (t.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference (scalarValue t) (inputPoint t)) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts s a ∧ Crypto.BlsG1Double.ARM64.ReturnFacts t b ∧
      a.readReg64 .x0 = 0#64 ∧ b.readReg64 .x0 = 0#64 ∧
      (∀ v, ¬(outerStack s).Contains v → ¬(entryOutput s).Contains v → a.mem.cells v = s.mem.cells v) ∧
      (∀ v, ¬(outerStack t).Contains v → ¬(entryOutput t).Contains v → b.mem.cells v = t.mem.cells v) := by
  have entryS := entry_pair_resources pcS loadedS liveS alignS memS codeS canonicalS
  have entryT := entry_pair_resources pcT loadedT liveT alignT memT codeT canonicalT
  have capTrace := capture_public (pcS.trans pcT.symm) same.stack alignS alignT entryS.aligned entryT.aligned entryS.writable entryT.writable
  have cpcS : (captured s).pc = base+44#64 := by rw [entryS.cap.pc,pcS]
  have cpcT : (captured t).pc = base+44#64 := by rw [entryT.cap.pc,pcT]
  obtain ⟨a,b,bodyEvents,pathA,pathB,bodyCount,bodyA,bodyB⟩ := initialized_pair cpcS cpcT
    (entryS.cap.stack.trans ((congrArg (·-528#64) same.stack).trans entryT.cap.stack.symm))
    (entryS.cap.result.trans (same.output.trans entryT.cap.result.symm))
    (entryS.cap.point.trans (same.point.trans entryT.cap.point.symm))
    (entryS.cap.scalar.trans (same.scalar.trans entryT.cap.scalar.symm))
    (entryS.path.keeps_code loadedS) (entryT.path.keeps_code loadedT)
    (entryS.cap.live.trans liveS) (entryT.cap.live.trans liveT)
    entryS.work entryT.work entryS.doubleCode entryT.doubleCode entryS.addCode entryT.addCode
    entryS.resources entryT.resources entryS.output entryT.output entryS.original entryT.original entryS.scalar entryT.scalar
  let za := runDecoded zeroStatus a
  let zb := runDecoded zeroStatus b
  obtain ⟨zpathA,zbodyA,zvalueA⟩ := exit_body (pathA.keeps_code (entryS.path.keeps_code loadedS)) bodyA
  obtain ⟨zpathB,zbodyB,zvalueB⟩ := exit_body (pathB.keeps_code (entryT.path.keeps_code loadedT)) bodyB
  have ztrace := zero_status_public (bodyA.pc.trans bodyB.pc.symm)
    (bodyA.stack.trans (entryS.cap.stack.trans ((congrArg (·-528#64) same.stack).trans (bodyB.stack.trans entryT.cap.stack).symm)))
  have exitS := exit_ready entryS.cap entryS.path (pathA.append zpathA) loadedS memS.stackValid memS.stackRead memS.outputAway entryS.aligned zbodyA
  have exitT := exit_ready entryT.cap entryT.path (pathB.append zpathB) loadedT memT.stackValid memT.stackRead memT.outputAway entryT.aligned zbodyB
  have linkS : za.mem.read64 (za.sp+432#64+8#64) = s.readReg64 .lr := by
    simpa [savedRegister] using exitS.saved ⟨1,by decide⟩
  have linkT : zb.mem.read64 (zb.sp+432#64+8#64) = s.readReg64 .lr := by
    simpa [savedRegister,← same.link] using exitT.saved ⟨1,by decide⟩
  have retTrace := return_public (zbodyA.pc.trans zbodyB.pc.symm)
    (exitS.stack.trans ((congrArg (·-528#64) same.stack).trans exitT.stack.symm))
    (s.readReg64 .lr) exitS.aligned exitT.aligned exitS.reads exitT.reads linkS linkT
  refine ⟨returned za,returned zb,(decodedEvents capture s ++ (bodyEvents++decodedEvents zeroStatus a)) ++ decodedEvents (callerLeave 432) za,
    (entryS.path.append (pathA.append zpathA)).append exitS.path,?_,?_,exitS.value,exitT.value,exitS.facts,exitT.facts,(return_status za).trans zvalueA,(return_status zb).trans zvalueB,exitS.frame,exitT.frame⟩
  · rw [capTrace,ztrace,retTrace]
    exact (entryT.path.append (pathB.append zpathB)).append exitT.path
  · simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length, bodyCount, stepsBound]



theorem functional_trace_ethlib {base : Word} {s t : State} (same : SamePublic s t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (loadedS : (program base).CodeLoaded s.mem) (loadedT : (program base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (alignS : s.spAligned = true) (alignT : t.spAligned = true)
    (memS : EntryMemory base s) (memT : EntryMemory base t) (codeS : EntryCode base s) (codeT : EntryCode base t)
    (canonicalS : BlsG1Neg.Valid (readPoint s.mem (s.readReg64 .x0)))
    (canonicalT : BlsG1Neg.Valid (readPoint t.mem (t.readReg64 .x0)))
    (curveS : BlsG1Double.onCurve (inputPoint s)) (curveT : BlsG1Double.onCurve (inputPoint t)) :
    ∃ a b events, LinkedExecution base s events a ∧ LinkedExecution base t events b ∧
      events.length = stepsBound ∧
      pointValue a.mem (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference (scalarValue s) (inputPoint s)) ∧
      pointValue b.mem (t.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference (scalarValue t) (inputPoint t)) ∧
      G1.projectiveEq (decode (readPoint a.mem (s.readReg64 .x2))) (G1.mulNat (inputPoint s) (scalarValue s)) = true ∧
      G1.projectiveEq (decode (readPoint b.mem (t.readReg64 .x2))) (G1.mulNat (inputPoint t) (scalarValue t)) = true ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts s a ∧ Crypto.BlsG1Double.ARM64.ReturnFacts t b ∧
      a.readReg64 .x0 = 0#64 ∧ b.readReg64 .x0 = 0#64 ∧
      (∀ v, ¬(outerStack s).Contains v → ¬(entryOutput s).Contains v → a.mem.cells v = s.mem.cells v) ∧
      (∀ v, ¬(outerStack t).Contains v → ¬(entryOutput t).Contains v → b.mem.cells v = t.mem.cells v) := by
  obtain ⟨a,b,events,pathA,pathB,count,valA,valB,retA,retB,statusA,statusB,frameA,frameB⟩ :=
    functional_trace same pcS pcT loadedS loadedT liveS liveT alignS alignT memS memT codeS codeT canonicalS canonicalT
  have boundS : scalarValue s < 2^256 := (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (s.readReg64 .x1)).value_lt
  have boundT : scalarValue t < 2^256 := (Crypto.P256.ModAdd.ARM64.readLimbs t.mem (t.readReg64 .x1)).value_lt
  have projS := Crypto.BlsG1Mul.reference_projective_all (scalarValue s) (inputPoint s) boundS curveS
  have projT := Crypto.BlsG1Mul.reference_projective_all (scalarValue t) (inputPoint t) boundT curveT
  have decodedS := (Crypto.BlsG1Mul.decoded_point valA).2
  have decodedT := (Crypto.BlsG1Mul.decoded_point valB).2
  refine ⟨a,b,events,pathA,pathB,count,valA,valB,?_,?_,retA,retB,statusA,statusB,frameA,frameB⟩
  · rw [decodedS]; exact projS
  · rw [decodedT]; exact projT

#print axioms functional_trace_ethlib

#print axioms functional_trace
end Crypto.BlsG1Mul.ARM64.Standard
