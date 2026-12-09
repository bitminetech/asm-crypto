import Proofs.BlsFpNeg.ARM64StandardActualReplay
import Proofs.BlsFpNeg.ARM64StandardTrace

namespace Crypto.BlsFpNeg.ARM64.Standard.Actual
open Crypto.ARM64.Imported
open Crypto.BlsFpNeg.ARM64.Standard
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFpNeg.ARM64.StandardTrace (publicArgsFor)

def mainBody : List Arm64.Instr :=
  loads ++ testZero ++ locate ++ loadConstants ++ difference ++ mask ++ stores

def returnTail : List Arm64.Instr := [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

set_option maxRecDepth 10000 in
theorem public_trace {base : BitVec 64} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (image base) s fullCode eventsS outS)
    (walkT : Replay (image base) t fullCode eventsT outT)
    (same : PublicRegisters (publicArgsFor 16 false) s t) : eventsS = eventsT := by
  have shape : fullCode = entryMoves ++ (mainBody ++ returnTail) := by
    simp [fullCode, program, mainBody, returnTail, List.append_assoc]
  rw [shape] at walkS walkT
  obtain ⟨left1, left2, eqL, entryL, restL⟩ := Crypto.BlsFpSqrt.ARM64.split_replay entryMoves walkS
  obtain ⟨right1, right2, eqR, entryR, restR⟩ := Crypto.BlsFpSqrt.ARM64.split_replay entryMoves walkT
  have entryPublic : left1 = right1 ∧ PublicRegisters ([0, 1, 17, 30] : List (BitVec 5))
      (runDecoded entryMoves s) (runDecoded entryMoves t) := by
    apply Crypto.AES128CTR.ARM64.replay_public_after_transfer entryL entryR same
    · decide +kernel
    · decide +kernel
    · decide +kernel
  obtain ⟨mainL, tailL, eL, bodyL, endL⟩ := Crypto.BlsFpSqrt.ARM64.split_replay mainBody restL
  obtain ⟨mainR, tailR, eR, bodyR, endR⟩ := Crypto.BlsFpSqrt.ARM64.split_replay mainBody restR
  have args : PublicRegisters (publicArgsFor 16 false)
      (runDecoded entryMoves s) (runDecoded entryMoves t) := by
    apply entryPublic.2.restrict
    simp [publicArgsFor, List.Subset]
  obtain ⟨bodyEq, bodyPublic⟩ :=
    Crypto.BlsFpNeg.ARM64.StandardTrace.trace_with_public bodyL bodyR args (by decide +kernel)
  have tailEq := (Crypto.AES128CTR.ARM64.replay_public endL endR bodyPublic
    (by simp [returnTail, Crypto.AES128CTR.ARM64.needsFlags]) (by decide +kernel)).1
  rw [eqL, eqR, eL, eR, entryPublic.1, bodyEq, tailEq]

#print axioms public_trace
end Crypto.BlsFpNeg.ARM64.Standard.Actual
