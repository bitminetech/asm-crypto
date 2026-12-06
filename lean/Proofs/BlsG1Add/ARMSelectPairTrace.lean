import Proofs.BlsG1Add.ARMSelectPair
import Proofs.BlsG1Double.ARMSelectTrace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.BlsG1Double.ARM64 (observation pairAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

/-- The pair iteration exposes only instruction positions and six public memory windows. -/
def pairEvents (s : State) : List InstructionObservation :=
  [observation s.pc s.sp (pairAccesses false (generalCandidate s)),
   observation (s.pc+4#64) s.sp (pairAccesses false (doubleCandidate s)),
   observation (s.pc+8#64) s.sp (pairAccesses false (infinityCandidate s)),
   observation (s.pc+12#64) s.sp [],
   observation (s.pc+16#64) s.sp [],
   observation (s.pc+20#64) s.sp [],
   observation (s.pc+24#64) s.sp [],
   observation (s.pc+28#64) s.sp [],
   observation (s.pc+32#64) s.sp [],
   observation (s.pc+36#64) s.sp (pairAccesses false (originalFirst s)),
   observation (s.pc+40#64) s.sp [],
   observation (s.pc+44#64) s.sp [],
   observation (s.pc+48#64) s.sp [],
   observation (s.pc+52#64) s.sp (pairAccesses false (originalSecond s)),
   observation (s.pc+56#64) s.sp [],
   observation (s.pc+60#64) s.sp [],
   observation (s.pc+64#64) s.sp [],
   observation (s.pc+68#64) s.sp (pairAccesses true (destination s))]

theorem pair_trace (s : State)
    (first : PairReads s.mem (originalFirst s)) (second : PairReads s.mem (originalSecond s))
    (gen : PairReads s.mem (generalCandidate s)) (dbl : PairReads s.mem (doubleCandidate s))
    (inf : PairReads s.mem (infinityCandidate s)) (target : PairWrites s.mem (destination s)) :
    decodedEvents selectionPair s = pairEvents s := by
  rcases first with ⟨f₀, f₁⟩
  rcases second with ⟨q₀, q₁⟩
  rcases gen with ⟨g₀, g₁⟩
  rcases dbl with ⟨d₀, d₁⟩
  rcases inf with ⟨i₀, i₁⟩
  rcases target with ⟨w₀, w₁⟩
  simp (config := {decide := true}) [originalFirst, originalSecond, destination,
    generalCandidate, doubleCandidate, infinityCandidate, State.readReg64, Arm64.RegFile.read]
    at f₀ f₁ q₀ q₁ g₀ g₁ d₀ d₁ i₀ i₁ w₀ w₁
  simp (config := {decide := true}) [selectionPair, compare, choosePair, loadPair, pairEvents, observation, pairAccesses,
      decodedEvents, instructionObservation, dataAccesses, Arm64.MemWidth.bytes,
      originalFirst, originalSecond, destination, generalCandidate, doubleCandidate, infinityCandidate,
      runDecoded, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execLdp, Arm64.execCondSelect,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.ConditionHolds,
      Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC, State.setMem,
      State.setPState, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, f₀, f₁, q₀, q₁, g₀, g₁, d₀, d₁, i₀, i₁, w₀, w₁, BitVec.add_assoc]

end Crypto.BlsG1Add.ARM64
