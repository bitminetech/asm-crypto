import Proofs.BlsFp2MulNrStandard.ARMEntry

set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Poly1305.ARM64 (Replay call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

theorem upper_regs (s : State) :
    (setUpper s).readReg64 .x0 = s.readReg64 .x19 ∧
    (setUpper s).readReg64 .x1 = s.readReg64 .x20 ∧
    (setUpper s).readReg64 .x2 = s.readReg64 .x21 + 48#64 := by
  constructor
  · simp (config := {decide := true}) [setUpper, State.readReg64, State.writeReg64, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2]
  · constructor <;>
    simp (config := {decide := true}) [setUpper, State.readReg64, State.writeReg64, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2]

theorem prepare_path {base : Word} {t : State}
    (atMiddle : t.pc = base + BitVec.ofNat 64 40) (live : t.status = .Running)
    (loaded : (wrapper base).CodeLoaded t.mem) :
    ∃ events, Replay (wrapper base) t upperArgs events (setUpper t) ∧
      Path base t (events ++ [instructionObservation (branch true 52) (setUpper t)])
        (invoke true base (setUpper t)) := by
  obtain ⟨events, replay, argsPath⟩ := wrapper_path checked_fragments.2.2.1 atMiddle
    loaded ((congrArg State.status (upper_effect t)).trans live)
  rw [upper_effect] at replay argsPath
  have next : (setUpper t).pc = base + BitVec.ofNat 64 52 := by
    change t.pc + 12#64 = _
    rw [atMiddle, BitVec.add_assoc]
    rfl
  have branch := branch_path next (by decide) checked_fragments.2.2.2.1
    (argsPath.keeps_code loaded) live
  have effectBranch := branch_effect true next
  simp only [if_true] at effectBranch
  rw [effectBranch] at branch
  exact ⟨events, replay, argsPath.append branch⟩

theorem middle_path {base : Word} (c : Call base) (low : Ready c false (startLow base c.cpu))
    {prior : List InstructionObservation} (earlier : Path base c.cpu prior (finishChild (startLow base c.cpu))) :
    ∃ events, Replay (wrapper base) (finishChild (startLow base c.cpu)) upperArgs events
      (setUpper (finishChild (startLow base c.cpu))) ∧
      Path base (finishChild (startLow base c.cpu))
        (events ++ [instructionObservation (branch true 52) (setUpper (finishChild (startLow base c.cpu)))])
        (startHigh base c.cpu) := by
  have effect := child_effect low
  have pc := effect.pc.trans (invoke_link (entered c.cpu) base false)
  exact prepare_path pc (effect.live.trans c.live) (earlier.keeps_code c.wrapperLoaded)

end Crypto.BlsFp2MulNrStandard.ARM64
