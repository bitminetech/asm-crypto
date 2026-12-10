import Proofs.BlsG1InSubgroup.ARMComparePublic
import Proofs.BlsG1InSubgroup.ARMCompareReference
import Proofs.BlsG1Mul.ARMStandardFunctional

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.ARM64 (boolWord ScanEffect)
open Crypto.BlsG1Double (decode readPoint pointValue point_value decode_coordinates)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)

structure ProbeResult (base : Word) (kind : StartProbe) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (kind.position + 52)
  effect : ScanEffect s t 52#64
  live : t.status = .Running
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  infinity : kind = .product → t.readReg64 .x21 = s.readReg64 .x21
  flag : t.readReg64 kind.flag = boolWord (kind.test ((readWords s.mem (kind.scan.address s)).value == 0))

theorem probe_pair {base : Word} {s t : State} (kind : StartProbe)
    (pcS : s.pc = base + BitVec.ofNat 64 kind.position) (pcT : t.pc = base + BitVec.ofNat 64 kind.position)
    (loadedS : (wrapperImageAt base .wrapper).CodeLoaded s.mem)
    (loadedT : (wrapperImageAt base .wrapper).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (readS : Reads s.mem (kind.scan.address s)) (readT : Reads t.mem (kind.scan.address t))
    (sp : s.sp = t.sp) (addr : kind.scan.address s = kind.scan.address t) :
    ∃ outS outT trace, trace.length = 13 ∧
      LinkedExecution (wrapperImageAt base) s trace outS ∧
      LinkedExecution (wrapperImageAt base) t trace outT ∧
      ProbeResult base kind s outS ∧ ProbeResult base kind t outT := by
  obtain ⟨outS, traceS, pathS, frameS, inputS, outputS, infS, flagS, _, eventsS⟩ :=
    start_probe kind pcS loadedS liveS readS
  obtain ⟨outT, traceT, pathT, frameT, inputT, outputT, infT, flagT, _, eventsT⟩ :=
    start_probe kind pcT loadedT liveT readT
  have trace : traceS = traceT := by
    rw [eventsS, eventsT, kind.observations s readS, kind.observations t readT, pcS, pcT, sp, addr]
  have nextS : outS.pc = base + BitVec.ofNat 64 (kind.position + 52) := by
    rw [frameS.pc, pcS, BitVec.add_assoc, BitVec.ofNat_add]
  have nextT : outT.pc = base + BitVec.ofNat 64 (kind.position + 52) := by
    rw [frameT.pc, pcT, BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨outS, outT, traceS, ?_, pathS, trace ▸ pathT,
    ⟨nextS, frameS, frameS.live.trans liveS, inputS, outputS, infS, flagS⟩,
    ⟨nextT, frameT, frameT.live.trans liveT, inputT, outputT, infT, flagT⟩⟩
  rw [eventsS, decodedEvents_length]
  cases kind <;> decide +kernel

theorem point_infinity_bit {s : State} {ptr : Word}
    (canonical : BlsG1Neg.Valid (readPoint s.mem ptr)) :
    ((readWords s.mem (ptr+96#64)).value == 0) = (decode (readPoint s.mem ptr)).isInfinity := by
  have rep : pointValue s.mem ptr = BlsG1Double.coordinates (decode (readPoint s.mem ptr)) := by
    rw [point_value, decode_coordinates _ canonical]
  have z := congrArg (fun v : Nat × Nat × Nat => v.2.2) rep
  change (readWords s.mem (ptr+96#64)).value = BlsFp6Mul.fromFp (decode (readPoint s.mem ptr)).z at z
  rw [z]
  exact fp_zero_word _

end Crypto.BlsG1InSubgroup.ARM64
