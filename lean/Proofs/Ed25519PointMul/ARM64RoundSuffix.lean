import Proofs.Ed25519PointMul.ARM64Calls
import Proofs.Ed25519PointMul.ARM64Select
import Proofs.Ed25519PublicKey.ARM64PointMaskTrace
import Proofs.Ed25519PublicKey.ARM64PointLatchTrace

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked PureOperation)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted)
open Crypto.Ed25519.PublicKey.ARM64
  (SelectInput selectPrefix selectPrefix_effect scalarSelected scalarAddress afterMulLatch observeDecoded
    observations_exact maskTrace mulMask_observes selectLoopTrace selectTrace selectAddress selectOther
    SelectGrant selectWord_observes latchEvents mulLatch_observes)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

theorem maskReplay {base : Word} {s : State} (pc : s.pc = base + 236#64)
    (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (scalarAddress s) 1 = true) :
    ∃ events, LinkedExecution (image base) s events (maskReady s) ∧ events.length = 7 ∧ events = maskTrace s.pc s.sp (scalarAddress s) := by
  have phases := mulMask_replays base s pc text live readable
  obtain ⟨loadEvents, load⟩ := phases.reads
  obtain ⟨tailEvents, close⟩ := phases.finish
  have loadPath := replay_linked (imageAt := image base) (routine := Routine.parent) load
    (checkStraightLine_permitted mask_decodes.1)
  have endPath := replay_linked (imageAt := image base) (routine := Routine.parent) close
    (checkStraightLine_permitted mask_decodes.2.2)
  have one : LinkedExecution (image base) (maskLoaded s)
      [instructionObservation scalarShift (maskLoaded s)] (maskShifted s) := by
    cases phases.shift with
    | step running site fetched _ =>
      exact LinkedExecution.step (imageAt := image base) (routine := Routine.parent)
        (.pure (.variableShiftRight64 .x9 .x9 .x10)) running site fetched
        (.nil _ close.running)
  refine ⟨_, loadPath.append (one.append endPath), ?_, ?_⟩
  · rw [List.length_append, List.length_append, load.event_count, close.event_count]
    rfl
  · rw [observations_exact load, observations_exact close]
    exact mulMask_observes s readable

theorem selectReplay {base : Word} {s : State} (bit : Bool) (ready : SelectInput s bit)
    (pc : s.pc = base + 264#64) (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (n : Nat) (bound : n ≤ 16) :
    ∃ events, LinkedExecution (image base) s events (selectPrefix s n) ∧ events.length = 10 * n ∧ events = selectLoopTrace s.pc s.sp n := by
  induction n with
  | zero => exact ⟨[], .nil _ live, rfl, rfl⟩
  | succ n ih =>
    have before := selectPrefix_effect s bit ready n (by omega)
    have after := selectPrefix_effect s bit ready (n+1) bound
    obtain ⟨earlier, replay, count, knownTrace⟩ := ih (by omega)
    have here : (selectPrefix s n).pc = base + 264#64 := by
      rw [before.pc, if_pos (by omega), BitVec.add_zero, pc]
    have next : (runDecoded mulSelectWord (selectPrefix s n)).status = .Running :=
      after.status.trans live
    obtain ⟨last, step, stepCount, trace⟩ := localFragment_exact
      pointMul_decodes.2.2.2.2.2.2.2.2.2.2.1 here (replay.keeps_code text) next
    refine ⟨_, replay.append step, ?_, ?_⟩
    · rw [List.length_append, count, stepCount, Nat.mul_succ]
      rfl
    · let i : Fin 16 := ⟨n, by omega⟩
      let mid := selectPrefix s n
      have lhs : selectAddress mid = s.sp + wordOffset n := by rw [selectAddress, before.stack, before.cursor]
      have rhs : selectOther mid = s.sp + (wordOffset n + 128#64) := by rw [selectOther, before.stack, before.cursor]
      have access : SelectGrant mid := by
        constructor
        · unfold Arm64.State.spAligned
          rw [before.stack]
          exact ready.aligned
        · rw [lhs, before.memory]
          exact writeWords_canRead _ _ _ _ _ _ (ready.readable i)
        · rw [rhs, before.memory]
          exact writeWords_canRead _ _ _ _ _ _ (ready.right i)
        · rw [lhs, before.memory, writeWords_canWrite]
          exact ready.write i
      have shape : observeDecoded mulSelectWord (selectPrefix s n) = selectTrace (selectPrefix s n).pc (selectPrefix s n).sp i :=
        selectWord_observes mid i access before.cursor
      rw [knownTrace, trace, shape, before.stack, here, ← pc,
        selectLoopTrace, dif_pos (show n < 16 from i.isLt)]


def suffixEvents (base : BitVec 64) (s : State) (i : Fin 256) : List InstructionObservation :=
  maskTrace (base + 236#64) s.sp (scalarAddress s) ++
    (selectLoopTrace (base + 264#64) s.sp 16 ++ latchEvents (base + 304#64) s.sp i)

theorem suffixReplay {base : Word} {s : State}
    (pc : s.pc = base + 236#64) (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (scalarAddress s) 1 = true)
    (ready : SelectInput (maskReady s) (!scalarSelected s)) (i : Fin 256)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    ∃ events, LinkedExecution (image base) s events (afterMulLatch (selectPrefix (maskReady s) 16)) ∧
      events.length = 169 ∧ events = suffixEvents base s i := by
  have masked := mulMask_effect s readable
  obtain ⟨maskEvents, maskPath, maskCount, maskEventsShape⟩ := maskReplay pc text live readable
  have maskPC : (maskReady s).pc = base + 264#64 := by rw [masked.pc, pc, BitVec.add_assoc]; rfl
  obtain ⟨selectEvents, selectPath, selectCount, selectEventsShape⟩ := selectReplay _ ready maskPC
    (maskPath.keeps_code text) (masked.status.trans live) 16 (by decide)
  have selector := selectPrefix_effect (maskReady s) _ ready 16 (by decide)
  have lastPC : (selectPrefix (maskReady s) 16).pc = base + 304#64 := by
    rw [selector.pc, maskPC, if_neg (by decide : ¬ 16 < 16), BitVec.add_assoc]
    rfl
  have latch := Crypto.Ed25519.PublicKey.ARM64.mulLatch_effect (selectPrefix (maskReady s) 16) i
    (selector.index.trans (masked.index.trans index))
  have finalLive : (runDecoded mulLatch (selectPrefix (maskReady s) 16)).status = .Running :=
    latch.status.trans (selector.status.trans (masked.status.trans live))
  obtain ⟨latchObs, latchPath, latchCount, latchShape⟩ := localFragment_exact
    pointMul_decodes.2.2.2.2.2.2.2.2.2.2.2.1 lastPC
    (selectPath.keeps_code (maskPath.keeps_code text)) finalLive
  refine ⟨_, maskPath.append (selectPath.append latchPath), ?_, ?_⟩
  · rw [List.length_append, List.length_append, maskCount, selectCount, latchCount]
    rfl
  · have shape : observeDecoded mulLatch (selectPrefix (maskReady s) 16) =
      latchEvents (selectPrefix (maskReady s) 16).pc (selectPrefix (maskReady s) 16).sp i :=
      mulLatch_observes _ i (selector.index.trans (masked.index.trans index))
    rw [maskEventsShape, selectEventsShape, latchShape, shape, pc, maskPC, lastPC, selector.stack, masked.stack]
    rfl

end Crypto.Ed25519.PointMul.ARM64
