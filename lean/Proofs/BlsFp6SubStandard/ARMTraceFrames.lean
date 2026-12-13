import Proofs.BlsFp6SubStandard.ARMResult
import Proofs.BlsFp2SubStandard.ARMTrace

namespace Crypto.BlsFp6SubStandard.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public replay_public_after_transfer call_observation_public)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor)

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

open Crypto.BlsFp2SubStandard.ARM64 (publicEntry enter leave)

private def push := Instr.stp .W64 .x29 .lr (.PreIndex .sp (-48#64))
private def pop := Instr.ldp .W64 false .x29 .lr (.PostIndex .sp 48#64)

private def pushed (s : State) : State :=
  let slot := s.sp + (-48#64)
  let mem := (s.mem.writeSized .X64 slot (s.readReg64 .x29)).writeSized .X64
    (slot + 8#64) (s.readReg64 .lr)
  ((s.setMem mem).writeReg64 .sp slot).advancePC

private theorem push_effect (s : State) (live : (execute push s).status = .Running) :
    execute push s = pushed s := by
  have equation : execute push s =
      if !checkAddrSPAligned s (.PreIndex .sp (-48#64)) then s.setStatus (.Exception "SP alignment fault")
      else if !(s.mem.canWrite (s.sp + (-48#64)) 8 && s.mem.canWrite (s.sp + (-48#64) + 8#64) 8) then
        s.setStatus (.Exception "permission fault") else pushed s := rfl
  rw [equation] at live ⊢
  split at live
  · contradiction
  · rename_i unaligned
    rw [if_neg unaligned]
    split at live
    · contradiction
    · rename_i denied
      rw [if_neg denied]

private theorem allocated_projection (s : State) (m : Arm64.Memory) (p : Word) :
    let out := ((s.setMem m).writeReg64 .sp p).advancePC
    out.pc = s.pc + 4#64 ∧ out.sp = p ∧
      ∀ r : BitVec 5, out.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  cases s
  exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem pushed_projection (s : State) :
    (pushed s).pc = s.pc + 4#64 ∧ (pushed s).sp = s.sp + (-48#64) ∧
      ∀ r : BitVec 5, (pushed s).readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
  allocated_projection s _ (s.sp + (-48#64))

private theorem push_observation (s : State) (live : (execute push s).status = .Running) :
    instructionObservation push s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + (-48#64),
       [⟨true, s.sp + (-48#64), 8⟩, ⟨true, s.sp + (-48#64) + 8#64, 8⟩]⟩ := by
  change (⟨s.pc, (execute push s).pc, s.sp, (execute push s).sp, dataAccesses push s⟩ : InstructionObservation) = _
  rw [push_effect s live, (pushed_projection s).1, (pushed_projection s).2.1]
  rfl

private theorem pop_observation (s : State) (live : (execute pop s).status = .Running) :
    instructionObservation pop s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 48#64, [⟨false, s.sp, 8⟩, ⟨false, s.sp + 8#64, 8⟩]⟩ := by
  simp only [instructionObservation, pop, execute, execInstWithSvc, execLdp, evalAddrMode, State.readReg64, MemWidth.bytes, Bool.false_eq_true,
    ↓reduceIte, dataAccesses, BitVec.sub_eq_add_neg] at live ⊢
  repeat' split at live
  all_goals try simp only [status_set_status] at live
  all_goals try contradiction
  all_goals try simp only [*, Bool.false_eq_true, ↓reduceIte]
  all_goals rfl

private theorem push_reg (s : State) (live : (execute push s).status = .Running) (r : BitVec 5) :
    (execute push s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [push_effect s live]
  exact (pushed_projection s).2.2 r

theorem entry_public {code : Program} {s t outS outT : State} {eventsS eventsT : List InstructionObservation}
    (l : Replay code s enter eventsS outS) (r : Replay code t enter eventsT outT)
    (same : PublicRegisters publicEntry s t) : eventsS = eventsT := by
  change Replay code s (push :: enter.drop 1) eventsS outS at l
  change Replay code t (push :: enter.drop 1) eventsT outT at r
  cases l with
  | step _ _ _ tailL =>
    cases r with
    | step _ _ _ tailR =>
      have first : instructionObservation push s = instructionObservation push t := by
        rw [push_observation s tailL.running, push_observation t tailR.running, same.pc, same.stack]
      have after : PublicRegisters publicEntry (execute push s) (execute push t) :=
        ⟨congrArg InstructionObservation.nextPC first, congrArg InstructionObservation.nextSP first,
          fun r held => (push_reg s tailL.running r).trans ((same.values r held).trans (push_reg t tailR.running r).symm)⟩
      have rest := (replay_public tailL tailR after (fun h => by contradiction) (by decide +kernel)).1
      exact congrArg₂ List.cons first rest

private theorem ret_event {program : Program} {s out : State} {events : List InstructionObservation}
    (r : Replay program s [.ret .lr] events out) :
    events = [⟨s.pc, out.pc, s.sp, s.sp, []⟩] := by
  cases r with
  | step live _ _ tail =>
    cases tail with
    | nil =>
      rfl

theorem exit_public {code : Program} {s t outS outT : State} {eventsS eventsT : List InstructionObservation}
    (l : Replay code s leave eventsS outS) (r : Replay code t leave eventsT outT)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (ret : outS.pc = outT.pc) : eventsS = eventsT := by
  let restore := leave.take 2
  have split : leave = restore ++ [pop, .ret .lr] := rfl
  rw [split] at l r
  obtain ⟨firstL, lastL, eqL, rL, tailL⟩ := Crypto.BlsFpSqrt.ARM64.split_replay restore l
  obtain ⟨firstR, lastR, eqR, rR, tailR⟩ := Crypto.BlsFpSqrt.ARM64.split_replay restore r
  have publicRegs : PublicRegisters [] s t := ⟨pc, stack, fun _ h => by simp at h⟩
  obtain ⟨head, before⟩ := replay_public rL rR publicRegs (fun h => by contradiction) (by decide +kernel)
  rw [eqL, eqR, head]
  cases tailL with
  | step _ _ _ lastL =>
    cases tailR with
    | step _ _ _ lastR =>
      have penultimate : instructionObservation pop (runDecoded restore s) =
          instructionObservation pop (runDecoded restore t) := by
        rw [pop_observation _ lastL.running, pop_observation _ lastR.running, before.pc, before.stack]
      have pcFinal : (execute pop (runDecoded restore s)).pc = (execute pop (runDecoded restore t)).pc :=
        congrArg InstructionObservation.nextPC penultimate
      have spFinal : (execute pop (runDecoded restore s)).sp = (execute pop (runDecoded restore t)).sp :=
        congrArg InstructionObservation.nextSP penultimate
      rw [penultimate, ret_event lastL, ret_event lastR, pcFinal, spFinal, ret]

end Crypto.BlsFp6SubStandard.ARM64
