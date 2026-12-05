import Proofs.KzgFrInverse.ARMPublicBody
import Proofs.KzgFrInverse.ARMPublicReturn

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.HMACSHA256.ARM64 (restoreCode)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

private theorem finish_replay {base : Word} {s t : State} {e : ExponentWords} {value : Nat}
    (input : PowerInputs base s e) (body : BodyResult base s t e value) :
    ∃ events, Replay (imageAt base .power) t powerReturn events (finishedPower t) := by
  have done := return_path_effect body (input.output_grant body) (input.restore_grants body)
  exact fragment_replay power_exit_fetched body.exitPC body.returnGrants.powerCode done.2.2.2.2.1

private theorem public_final_addresses {s t : State} (known : PublicRegisters [19#5] s t) :
    PublicRegisters [11#5, 12#5] (resultPointers s) (resultPointers t) := by
  refine ⟨congrArg (· + 8#64) known.pc, known.stack, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact known.stack
  · exact known.values 19#5 (by decide)

private theorem final_address_trace {base : Word} {s t afterS afterT : State} {a b : List InstructionObservation}
    (left : Replay (imageAt base .power) s (resultCursors ++ (copyPair ++ copyPair) ++ releaseLocals) a afterS)
    (right : Replay (imageAt base .power) t (resultCursors ++ (copyPair ++ copyPair) ++ releaseLocals) b afterT)
    (known : PublicRegisters [19#5] s t)
    (fromS : ReadBlock s.mem s.sp) (fromT : ReadBlock t.mem t.sp)
    (areaS : OutputArea s) (areaT : OutputArea t) : a = b ∧ PublicRegisters [] afterS afterT := by
  simp only [List.append_assoc] at left right
  obtain ⟨l1, r1, piecesL, defL, afterL⟩ := split_replay resultCursors _ left
  obtain ⟨l2, r2, piecesR, defR, afterR⟩ := split_replay resultCursors _ right
  have cursorsTrace := (replay_public defL defR known (by intro h; contradiction) (by decide +kernel)).1
  rw [result_cursors_effect] at afterL afterR
  obtain ⟨aCopy, aRelease, partsL, copyL, releaseL⟩ := split_replay (copyPair ++ copyPair) releaseLocals afterL
  obtain ⟨bCopy, bRelease, partsR, copyR, releaseR⟩ := split_replay (copyPair ++ copyPair) releaseLocals afterR
  have copying := copy_trace_eq copyL copyR fromS fromT areaS.write areaT.write (public_final_addresses known)
  have beforeS := four_effect (resultPointers s) areaS.fromValid areaS.toValid areaS.apart fromS areaS.write
  have beforeT := four_effect (resultPointers t) areaT.fromValid areaT.toValid areaT.apart fromT areaT.write
  have samePC : (copiedResult s).pc = (copiedResult t).pc := beforeS.2.2.1.trans
    ((congrArg (· + 16#64) (public_final_addresses known).pc).trans beforeT.2.2.1.symm)
  have sameSP : (copiedResult s).sp = (copiedResult t).sp := beforeS.2.1.trans (known.stack.trans beforeT.2.1.symm)
  have releaseObservation := sp_immediate_observation_eq .ADD 64 false (copiedResult s) (copiedResult t) samePC sameSP
  have releaseTrace : aRelease = bRelease := by
    rw [releaseL.decoded_events, releaseR.decoded_events]
    exact congrArg (fun e => [e]) releaseObservation
  have singleton {u v : State} {events : List InstructionObservation}
      (run : Replay (imageAt base .power) u releaseLocals events v) : v = released u := by
    cases run with
    | step _ _ _ tail =>
      cases tail
      exact release_effect u
  have stateL := singleton releaseL
  have stateR := singleton releaseR
  change afterS = released (copiedResult s) at stateL
  change afterT = released (copiedResult t) at stateR
  refine ⟨?_, ?_⟩
  swap
  · rw [stateL, stateR]
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg (· + 4#64) samePC
    · simpa [released, Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.Reg.sp] using congrArg (· + 64#64) sameSP
    · intro _ h
      contradiction
  · rw [piecesL, piecesR, partsL, partsR, cursorsTrace, copying, releaseTrace]

private theorem finish_trace_eq {base : Word} {entryS entryT s t : State} {a b : List InstructionObservation}
    (left : Replay (imageAt base .power) s powerReturn a (finishedPower s))
    (right : Replay (imageAt base .power) t powerReturn b (finishedPower t))
    (restoreS : Restoration entryS (released (copiedResult s)))
    (restoreT : Restoration entryT (released (copiedResult t)))
    (same : PublicRegisters [19#5] s t)
    (fromS : ReadBlock s.mem s.sp) (fromT : ReadBlock t.mem t.sp)
    (areaS : OutputArea s) (areaT : OutputArea t)
    (link : entryS.readReg64 .lr = entryT.readReg64 .lr) : a = b := by
  have split : powerReturn = (resultCursors ++ (copyPair ++ copyPair) ++ releaseLocals) ++ restoreCode 96#64 := rfl
  rw [split] at left right
  obtain ⟨prefixS, restorePathS, eventS, beforeS, afterS⟩ := split_replay _ (restoreCode 96#64) left
  obtain ⟨prefixT, restorePathT, eventT, beforeT, afterT⟩ := split_replay _ (restoreCode 96#64) right
  have paired := final_address_trace beforeS beforeT same fromS fromT areaS areaT
  have stage (u : State) : runDecoded (resultCursors ++ (copyPair ++ copyPair) ++ releaseLocals) u =
      released (copiedResult u) := by
    rw [Crypto.Poly1305.ARM64.run_append, Crypto.Poly1305.ARM64.run_append, result_cursors_effect]
    exact release_effect (copiedResult u)
  rw [stage s, stage t] at paired
  rw [stage s] at afterS
  rw [stage t] at afterT
  have computed (u : State) : finishedPower u = runDecoded (restoreCode 96#64) (released (copiedResult u)) := by
    unfold finishedPower
    rw [split, Crypto.Poly1305.ARM64.run_append, stage]
  rw [computed s] at afterS
  rw [computed t] at afterT
  have done := restore_public afterS afterT restoreS restoreT paired.2.pc paired.2.stack link
  rw [eventS, eventT, paired.1, done]

theorem PowerInputs.paired_finish {base : Word} {s t u v : State} {e : ExponentWords} {aValue bValue : Nat}
    (a : PowerInputs base s e) (b : PowerInputs base t e)
    (left : BodyResult base s u e aValue) (right : BodyResult base t v e bValue)
    (stack : s.sp = t.sp) (dest : s.readReg64 .x0 = t.readReg64 .x0) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events, events.length = 14 ∧ LinkedExecution (imageAt base) u events (finishedPower u) ∧
      LinkedExecution (imageAt base) v events (finishedPower v) := by
  obtain ⟨aEvents, aRun⟩ := finish_replay a left
  obtain ⟨bEvents, bRun⟩ := finish_replay b right
  have publicState : PublicRegisters [19#5] u v := by
    refine ⟨left.exitPC.trans right.exitPC.symm, left.locals.trans ((congrArg (· - 160#64) stack).trans right.locals.symm), ?_⟩
    intro r inMask
    simp only [List.mem_singleton] at inMask
    subst r
    exact left.destination.trans (dest.trans right.destination.symm)
  have trace := finish_trace_eq aRun bRun (a.restore_grants left) (b.restore_grants right) publicState
    left.returnGrants.productMemory.leftRead right.returnGrants.productMemory.leftRead
    (a.output_grant left) (b.output_grant right) link
  have granted := checkStraightLine_permitted power_exit_fetched
  have first := replay_linked (imageAt := imageAt base) (routine := Image.power) aRun granted
  have last := replay_linked (imageAt := imageAt base) (routine := Image.power) bRun granted
  exact ⟨_, aRun.event_count, first, trace.symm ▸ last⟩

theorem PowerInputs.paired {base : Word} {s t : State} (a : PowerInputs base s) (b : PowerInputs base t)
    (stack : s.sp = t.sp) (dest : s.readReg64 .x0 = t.readReg64 .x0)
    (source : s.readReg64 .x1 = t.readReg64 .x1)
    (exponent : s.readReg64 .x2 = t.readReg64 .x2)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events, events.length ≤ 114798 ∧ LinkedExecution (imageAt base) s events (powerResult s) ∧
      LinkedExecution (imageAt base) t events (powerResult t) := by
  obtain ⟨one, aCount, firstS, firstT⟩ := a.paired_body b stack source exponent
  obtain ⟨two, bCount, afterS, afterT⟩ := a.paired_finish b a.arithmetic b.arithmetic stack dest link
  have limit : (one ++ two).length ≤ 114798 := by rw [List.length_append, bCount]; omega
  exact ⟨one ++ two, limit, firstS.append afterS, firstT.append afterT⟩

end Crypto.Kzg.FrInverse.ARM64
