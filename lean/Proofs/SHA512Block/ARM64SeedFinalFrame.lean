import Proofs.SHA512Block.ARM64SeedFinalBody
import Std.Tactic.BVDecide
import Proofs.SHA512Block.ARM64FinalFrameEffects
import Proofs.SHA512Block.ARM64SeedDigestReference
import Proofs.SHA512Block.ARM64SeedUpdate

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

private theorem finalArgs_checked : checkStraightLine seedFinalProgram 28 finalArgs = true := by decide +kernel

theorem finalStart_replays (base : Word) (s : Arm64.State) (frame : SeedFrameGrants s)
    (entry : s.pc = base) (code : (seedFinalProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    FinalPath base s (finalStarted s) ∧ (finalStarted s).pc = base + 40#64 ∧
      (finalStarted s).status = .Running := by
  have saved := seedFrame_enter .finalize s frame
  have entryPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using entry
  have first : FinalPath base s (finalSaved s) :=
    FinalPath.fragment (seedFrames_decodes .finalize).1 entryPC code (saved.status.trans live)
  have args := finalArgs_effect (finalSaved s)
  have savedPC : (finalSaved s).pc = base + 28#64 := (finalSaved_pc s frame).trans (congrArg (· + 28#64) entry)
  have ready := args.status.trans (saved.status.trans live)
  have second := FinalPath.fragment finalArgs_checked savedPC (first.keepCode code) ready
  refine ⟨first.trans second, ?_, ready⟩
  rw [show (finalStarted s).pc = _ from args.pc, savedPC, BitVec.add_assoc]
  rfl

private theorem finalStatus_checked : checkStraightLine seedFinalProgram 196 seedStatusZero = true := by decide +kernel

theorem finalReturn_replays (base : Word) (s ready : Arm64.State)
    (frame : SeedFrameReturn .finalize s (finalReturning ready))
    (pc : ready.pc = base + 196#64) (code : (seedFinalProgram base).CodeLoaded ready.mem)
    (live : s.status = .Running) :
    FinalPath base ready (finalReturned ready) ∧
      SeedFrameRestored s (finalReturning ready) (finalReturned ready) := by
  have status : (finalReturning ready).status = .Running := frame.status.trans live
  have zeroPC : (finalReturning ready).pc = base + 200#64 := by
    change ready.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have step := FinalPath.fragment finalStatus_checked pc code status
  have restored := seedFrame_leave .finalize s (finalReturning ready) frame
  have tail := FinalPath.fragment (seedFrames_decodes .finalize).2 zeroPC (step.keepCode code)
    (restored.status.trans live)
  exact ⟨step.trans tail, restored⟩

end Crypto.SHA512Block.ARM64
