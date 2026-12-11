import Proofs.Ed25519PointMul.ARM64Calls
import Proofs.Ed25519PointMul.ARM64Select

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked PureOperation)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted)
open Crypto.Ed25519.PublicKey.ARM64
  (SelectInput selectPrefix selectPrefix_effect scalarSelected scalarAddress afterMulLatch)

theorem maskReplay {base : Word} {s : State} (pc : s.pc = base + 236#64)
    (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (scalarAddress s) 1 = true) :
    ∃ events, LinkedExecution (image base) s events (maskReady s) ∧ events.length = 7 := by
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
  refine ⟨_, loadPath.append (one.append endPath), ?_⟩
  rw [List.length_append, List.length_append, load.event_count, close.event_count]
  rfl

theorem selectReplay {base : Word} {s : State} (bit : Bool) (ready : SelectInput s bit)
    (pc : s.pc = base + 264#64) (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (n : Nat) (bound : n ≤ 16) :
    ∃ events, LinkedExecution (image base) s events (selectPrefix s n) ∧ events.length = 10 * n := by
  induction n with
  | zero => exact ⟨[], .nil _ live, rfl⟩
  | succ n ih =>
    have before := selectPrefix_effect s bit ready n (by omega)
    have after := selectPrefix_effect s bit ready (n+1) bound
    obtain ⟨earlier, replay, count⟩ := ih (by omega)
    have here : (selectPrefix s n).pc = base + 264#64 := by
      rw [before.pc, if_pos (by omega), BitVec.add_zero, pc]
    have next : (runDecoded mulSelectWord (selectPrefix s n)).status = .Running :=
      after.status.trans live
    obtain ⟨last, step, stepCount⟩ := localFragment
      pointMul_decodes.2.2.2.2.2.2.2.2.2.2.1 here (replay.keeps_code text) next
    refine ⟨_, replay.append step, ?_⟩
    rw [List.length_append, count, stepCount, Nat.mul_succ]
    rfl

theorem suffixReplay {base : Word} {s : State}
    (pc : s.pc = base + 236#64) (text : (pointMulProgram base).CodeLoaded s.mem) (live : s.status = .Running)
    (readable : s.mem.canRead (scalarAddress s) 1 = true)
    (ready : SelectInput (maskReady s) (!scalarSelected s)) (i : Fin 256)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    ∃ events, LinkedExecution (image base) s events (afterMulLatch (selectPrefix (maskReady s) 16)) ∧
      events.length = 169 := by
  have masked := mulMask_effect s readable
  obtain ⟨maskEvents, maskPath, maskCount⟩ := maskReplay pc text live readable
  have maskPC : (maskReady s).pc = base + 264#64 := by rw [masked.pc, pc, BitVec.add_assoc]; rfl
  obtain ⟨selectEvents, selectPath, selectCount⟩ := selectReplay _ ready maskPC
    (maskPath.keeps_code text) (masked.status.trans live) 16 (by decide)
  have selector := selectPrefix_effect (maskReady s) _ ready 16 (by decide)
  have lastPC : (selectPrefix (maskReady s) 16).pc = base + 304#64 := by
    rw [selector.pc, maskPC, if_neg (by decide : ¬ 16 < 16), BitVec.add_assoc]
    rfl
  have latch := Crypto.Ed25519.PublicKey.ARM64.mulLatch_effect (selectPrefix (maskReady s) 16) i
    (selector.index.trans (masked.index.trans index))
  have finalLive : (runDecoded mulLatch (selectPrefix (maskReady s) 16)).status = .Running :=
    latch.status.trans (selector.status.trans (masked.status.trans live))
  obtain ⟨latchEvents, latchPath, latchCount⟩ := localFragment
    pointMul_decodes.2.2.2.2.2.2.2.2.2.2.2.1 lastPC
    (selectPath.keeps_code (maskPath.keeps_code text)) finalLive
  refine ⟨_, maskPath.append (selectPath.append latchPath), ?_⟩
  rw [List.length_append, List.length_append, maskCount, selectCount, latchCount]
  rfl

end Crypto.Ed25519.PointMul.ARM64
