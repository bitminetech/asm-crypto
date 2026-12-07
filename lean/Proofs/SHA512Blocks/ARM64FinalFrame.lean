import Proofs.SHA512Blocks.ARM64FinalHandoff
import Proofs.SHA512Block.ARM64FinalFrameEffects

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.final

private theorem entryChecked : checkStraightLine final 0 SeedRoutine.finalize.save = true := by decide +kernel
private theorem returnChecked : checkStraightLine final 200 SeedRoutine.finalize.restore = true := by decide +kernel
private theorem finalArgs_checked : checkStraightLine final 28 finalArgs = true := by decide +kernel

theorem start_replays (base : Word) (s : Arm64.State) (frame : SeedFrameGrants s)
    (entry : s.pc = base) (code : (final base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    FinalReplay bytes base s (finalStarted s) ∧ (finalStarted s).pc = base + 40#64 ∧
      (finalStarted s).status = .Running := by
  have saved := seedFrame_enter .finalize s frame
  have entryPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using entry
  have first : FinalReplay bytes base s (finalSaved s) :=
    FinalReplay.fragment entryChecked entryPC code (saved.status.trans live)
  have args := finalArgs_effect (finalSaved s)
  have savedPC : (finalSaved s).pc = base + 28#64 := (finalSaved_pc s frame).trans (congrArg (· + 28#64) entry)
  have ready := args.status.trans (saved.status.trans live)
  have second := FinalReplay.fragment finalArgs_checked savedPC (first.keepCode code) ready
  refine ⟨first.trans second, ?_, ready⟩
  rw [show (finalStarted s).pc = _ from args.pc, savedPC, BitVec.add_assoc]
  rfl

private theorem finalStatus_checked : checkStraightLine final 196 seedStatusZero = true := by decide +kernel

theorem return_replays (base : Word) (s ready : Arm64.State)
    (frame : SeedFrameReturn .finalize s (finalReturning ready))
    (pc : ready.pc = base + 196#64) (code : (final base).CodeLoaded ready.mem)
    (live : s.status = .Running) :
    FinalReplay bytes base ready (finalReturned ready) ∧
      SeedFrameRestored s (finalReturning ready) (finalReturned ready) := by
  have status : (finalReturning ready).status = .Running := frame.status.trans live
  have zeroPC : (finalReturning ready).pc = base + 200#64 := by
    change ready.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have step := FinalReplay.fragment finalStatus_checked pc code status
  have restored := seedFrame_leave .finalize s (finalReturning ready) frame
  have tail := FinalReplay.fragment returnChecked zeroPC (step.keepCode code)
    (restored.status.trans live)
  exact ⟨step.trans tail, restored⟩

theorem return_status (s : Arm64.State) : (finalReturned s).readReg64 .x0 = 0#64 := by
  let ready := finalReturning s
  have restores := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0)
    SeedRoutine.finalize.restore ready (by decide +kernel)
  have zero : ready.readReg64 .x0 = 0#64 := rfl
  exact (restores.regs 0#5 (by decide)).trans zero

end Crypto.SHA512Blocks.ARM64.Caller
