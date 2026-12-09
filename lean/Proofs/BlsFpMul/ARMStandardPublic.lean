import Proofs.BlsFpMul.ARMStandardABI
import Proofs.BlsFpMul.ARMStandardTrace
import Proofs.BlsFpSqrt.ARMTraceReplay

namespace Crypto.BlsFpMul.ARM64.StandardPublic

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay routineImage)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFpMul.ARM64.StandardTrace

def program (base : BitVec 64) : Arm64.Program := routineImage Standard.arm64Instructions base

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem public_trace {base : BitVec 64} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (program base) s stagedCode eventsS outS)
    (walkT : Replay (program base) t stagedCode eventsT outT)
    (same : PublicRegisters (StandardTrace.publicArgs .entry) s t) : eventsS = eventsT := by
  rw [staged_code_parts] at walkS walkT
  obtain ⟨s1, s2, es, ps, rs⟩ := Crypto.BlsFpSqrt.ARM64.split_replay enterFrame walkS
  obtain ⟨t1, t2, et, pt, rt⟩ := Crypto.BlsFpSqrt.ARM64.split_replay enterFrame walkT
  obtain ⟨preEq, prePublic⟩ := trace_with_public (constants := .entry) ps pt same (by decide +kernel)
  have preArgs : PublicRegisters (StandardTrace.publicArgs .entry) (runDecoded enterFrame s) (runDecoded enterFrame t) := by
    have phase : finalPhase .entry enterFrame = .entry := by decide +kernel
    simpa only [phase] using prePublic
  obtain ⟨s3, s4, es2, ms, rs2⟩ := Crypto.BlsFpSqrt.ARM64.split_replay stagedMoves rs
  obtain ⟨t3, t4, et2, mt, rt2⟩ := Crypto.BlsFpSqrt.ARM64.split_replay stagedMoves rt
  have movesPublic : s3 = t3 ∧ PublicRegisters ([0, 1, 2, 3, 30] : List (BitVec 5))
      (runDecoded stagedMoves (runDecoded enterFrame s)) (runDecoded stagedMoves (runDecoded enterFrame t)) := by
    apply Crypto.AES128CTR.ARM64.replay_public_after_transfer ms mt preArgs
    · decide +kernel
    · decide +kernel
    · decide +kernel
  obtain ⟨s5, s6, es3, bs, rs3⟩ := Crypto.BlsFpSqrt.ARM64.split_replay stagedBody rs2
  obtain ⟨t5, t6, et3, bt, rt3⟩ := Crypto.BlsFpSqrt.ARM64.split_replay stagedBody rt2
  have bodyArgs : PublicRegisters (StandardTrace.publicArgs .entry)
      (runDecoded stagedMoves (runDecoded enterFrame s)) (runDecoded stagedMoves (runDecoded enterFrame t)) := by
    apply movesPublic.2.restrict
    simp [StandardTrace.publicArgs, List.Subset]
  obtain ⟨bodyEq, bodyPublic⟩ := trace_with_public (constants := .entry) bs bt bodyArgs (by decide +kernel)
  have tailArgs : PublicRegisters (StandardTrace.publicArgs .rounds)
      (runDecoded stagedBody (runDecoded stagedMoves (runDecoded enterFrame s)))
      (runDecoded stagedBody (runDecoded stagedMoves (runDecoded enterFrame t))) := by
    have phase : finalPhase .entry stagedBody = .rounds := by decide +kernel
    simpa only [phase] using bodyPublic
  obtain ⟨s7, s8, es4, ss, ls⟩ := Crypto.BlsFpSqrt.ARM64.split_replay [stagedStatus] rs3
  obtain ⟨t7, t8, et4, st, lt⟩ := Crypto.BlsFpSqrt.ARM64.split_replay [stagedStatus] rt3
  obtain ⟨statusEq, statusPublic⟩ := Crypto.AES128CTR.ARM64.replay_public ss st tailArgs
    (by simp [Crypto.AES128CTR.ARM64.needsFlags, stagedStatus]) (by decide +kernel)
  obtain ⟨leaveEq, _⟩ := trace_with_public (constants := .rounds) ls lt statusPublic (by decide +kernel)
  rw [es, et, es2, et2, es3, et3, es4, et4, preEq, movesPublic.1, bodyEq, statusEq, leaveEq]

end Crypto.BlsFpMul.ARM64.StandardPublic
