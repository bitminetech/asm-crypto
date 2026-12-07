import Proofs.SHA512Blocks.ARM64OrdinaryWrapper
import Proofs.SHA512Block.ARM64SeedFrameTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Block.ARM64 (SeedRoutine SeedFrameReturn seedFrame_leave seedFrame_restorePublic
  seedStatusZero finalReturning)

set_option maxRecDepth 8192 in
theorem restore_trace_at {image : List (Array UInt8)} (routine : SeedRoutine) {base : Word}
    {entryA entryB s t : Arm64.State}
    (zero : checkStraightLine (routineImage image) (routine.restoreOffset - 4) seedStatusZero = true)
    (restore : checkStraightLine (routineImage image) routine.restoreOffset routine.restore = true)
    (frameA : SeedFrameReturn routine entryA (finalReturning s))
    (frameB : SeedFrameReturn routine entryB (finalReturning t))
    (pcS : s.pc = base + BitVec.ofNat 64 (routine.restoreOffset - 4))
    (pcT : t.pc = base + BitVec.ofNat 64 (routine.restoreOffset - 4))
    (textS : (routineImage image base).CodeLoaded s.mem)
    (textT : (routineImage image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : entryA.sp = entryB.sp) (link : entryA.readReg64 .lr = entryB.readReg64 .lr) :
    ∃ events, LinkedReplay s events (runDecoded routine.restore (finalReturning s)) ∧
      LinkedReplay t events (runDecoded routine.restore (finalReturning t)) ∧ events.length ≤ 32 := by
  have fields (state : Arm64.State) : (finalReturning state).status = state.status ∧
      (finalReturning state).sp = state.sp ∧ (finalReturning state).pc = state.pc + 4#64 := ⟨rfl, rfl, rfl⟩
  obtain ⟨a, first⟩ := fragment_replay zero pcS textS ((fields s).1.trans liveS)
  obtain ⟨b, second⟩ := fragment_replay zero pcT textT ((fields t).1.trans liveT)
  have sameSP := frameA.stack.trans ((congrArg (fun q : Word => q - 96#64 - routine.locals) sp).trans frameB.stack.symm)
  have oldSP := (fields s).2.1.symm.trans (sameSP.trans (fields t).2.1)
  have agreed : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, oldSP, by simp⟩
  have same := replay_public first second agreed (by intro impossible; contradiction) (by decide +kernel)
  have known (state : Arm64.State) (pc : state.pc = base + BitVec.ofNat 64 (routine.restoreOffset - 4)) :
      (finalReturning state).pc = base + BitVec.ofNat 64 routine.restoreOffset := by
    rw [(fields state).2.2, pc, BitVec.add_assoc]
    cases routine <;> rfl
  have forms := checkStraightLine_permitted zero
  have statusA := (seedFrame_leave routine entryA _ frameA).status.trans
    (frameA.status.symm.trans ((fields s).1.trans liveS))
  have statusB := (seedFrame_leave routine entryB _ frameB).status.trans
    (frameB.status.symm.trans ((fields t).1.trans liveT))
  obtain ⟨left, p⟩ := fragment_replay restore (known s pcS) (first.keeps_code forms textS) statusA
  obtain ⟨right, q⟩ := fragment_replay restore (known t pcT) (second.keeps_code forms textT) statusB
  have matching := p.decoded_events.trans
    ((seedFrame_restorePublic routine frameA frameB ((known s pcS).trans (known t pcT).symm) sp link).trans
      q.decoded_events.symm)
  have ending := linkLocal (checkStraightLine_permitted restore)
  refine ⟨a ++ left, (LinkedReplay.from first (linkLocal forms)).append (LinkedReplay.from p ending),
    (same.1.symm ▸ LinkedReplay.from second (linkLocal forms)).append (matching.symm ▸ LinkedReplay.from q ending), ?_⟩
  simp only [List.length_append, first.event_count, p.event_count]
  cases routine <;> decide +kernel

end Crypto.SHA512Blocks.ARM64.Caller
