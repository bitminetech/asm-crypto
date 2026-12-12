import Proofs.BlsFp2MulNrStandard.ARMResult

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public replay_public_after_transfer call_observation_public)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor)

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def publicEntry : List (BitVec 5) := [0#5, 1#5, 30#5]

theorem leaf_public {base : Word} {a b : Call base} {s t : State} {hi : Bool}
    (l : Ready a hi s) (r : Ready b hi t) (same : PublicRegisters publicEntry a.cpu b.cpu)
    (stack : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) :
    PublicRegisters (publicArgsFor 16 false) s t := by
  have leftAddress : (left a.cpu).base = (left b.cpu).base := same.values 0#5 (by decide)
  have rightAddress : (right a.cpu).base = (right b.cpu).base := same.values 0#5 (by decide)
  have outAddress : (dst a.cpu).base = (dst b.cpu).base := same.values 1#5 (by decide)
  refine ⟨l.atChild.trans r.atChild.symm, stack, ?_⟩
  intro reg used
  simp [publicArgsFor] at used
  rcases used with h | h | h | h <;> subst reg
  · rw [l.a, r.a, lane, lane, Crypto.HMACSHA256.regionSlice, Crypto.HMACSHA256.regionSlice, leftAddress]
  · rw [l.b, r.b, lane, lane, Crypto.HMACSHA256.regionSlice, Crypto.HMACSHA256.regionSlice, rightAddress]
  · rw [l.out, r.out, lane, lane, Crypto.HMACSHA256.regionSlice, Crypto.HMACSHA256.regionSlice, outAddress]
  · exact link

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

theorem entry_public {base : Word} {s t outS outT : State} {eventsS eventsT : List InstructionObservation}
    (l : Replay (wrapper base) s enter eventsS outS) (r : Replay (wrapper base) t enter eventsT outT)
    (same : PublicRegisters publicEntry s t) : eventsS = eventsT := by
  change Replay (wrapper base) s (push :: enter.drop 1) eventsS outS at l
  change Replay (wrapper base) t (push :: enter.drop 1) eventsT outT at r
  cases l with
  | step _ _ _ tailL =>
    cases r with
    | step _ _ _ tailR =>
      have first : instructionObservation push s = instructionObservation push t := by
        rw [push_observation s tailL.running, push_observation t tailR.running, same.pc, same.stack]
      have after : PublicRegisters publicEntry (execute push s) (execute push t) :=
        ⟨congrArg InstructionObservation.nextPC first, congrArg InstructionObservation.nextSP first,
          fun r held => (push_reg s tailL.running r).trans ((same.values r held).trans (push_reg t tailR.running r).symm)⟩
      let pre := (enter.drop 1).take 4
      let mov := move .x21 .x1
      let add := addImm .x20 .x0 48#12
      let post := enter.drop 7
      let known := 21#5 :: publicEntry
      let extended := 20#5 :: known
      have split : enter.drop 1 = pre ++ mov :: add :: post := rfl
      rw [split] at tailL tailR
      obtain ⟨_, _, eqL, prefixL, suffixL⟩ := Crypto.BlsFpSqrt.ARM64.split_replay pre tailL
      obtain ⟨_, _, eqR, prefixR, suffixR⟩ := Crypto.BlsFpSqrt.ARM64.split_replay pre tailR
      obtain ⟨pref, before⟩ := replay_public prefixL prefixR after (fun h => by contradiction) (by decide +kernel)
      cases suffixL with
      | step _ _ _ lastL =>
        cases suffixR with
        | step _ _ _ lastR =>
          obtain ⟨movObs, ready, _⟩ :=
            Crypto.AES128CTR.ARM64.public_transfer (outputs := known) (tail := add :: post)
              before (fun h => by contradiction) (by decide +kernel) lastL.running lastR.running
          have rest := (replay_public_after_transfer (outputs := extended)
            lastL lastR ready rfl (by decide +kernel) (by decide +kernel)).1
          rw [eqL, eqR, pref, movObs, rest, first]

private theorem ret_event {program : Program} {s out : State} {events : List InstructionObservation}
    (r : Replay program s [.ret .lr] events out) :
    events = [⟨s.pc, out.pc, s.sp, s.sp, []⟩] := by
  cases r with
  | step live _ _ tail =>
    cases tail with
    | nil =>
      rfl

theorem exit_public {base : Word} {s t outS outT : State} {eventsS eventsT : List InstructionObservation}
    (l : Replay (wrapper base) s leave eventsS outS) (r : Replay (wrapper base) t leave eventsT outT)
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

end Crypto.BlsFp2MulNrStandard.ARM64
