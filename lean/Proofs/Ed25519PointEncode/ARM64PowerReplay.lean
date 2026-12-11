import Proofs.Ed25519PointEncode.ARM64PowerCall

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch_effect linkedBranch_replays)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)

def powerPrepared (s : State) := runDecoded powerArgs (saved s)
def powerDisplacement := BitVec.ofNat 64 powerOffset - 52#64

theorem wrapperPowerParts {base : Word} (c : Invocation base) :
    ∃ savedSeen argsSeen,
      Replay (image base) c.cpu prologue savedSeen (saved c.cpu) ∧
      Replay (image base) (saved c.cpu) powerArgs argsSeen (powerPrepared c.cpu) ∧
      Replay (image base) (powerPrepared c.cpu) [.bl powerDisplacement]
        [instructionObservation (.bl powerDisplacement) (powerPrepared c.cpu)] (powerEntry c.cpu) ∧
      (saved c.cpu).pc = base + 32#64 ∧ (powerPrepared c.cpu).pc = base + 52#64 := by
  have savedRunning : (saved c.cpu).status = .Running := by
    rw [c.saved_effect]
    exact c.live
  have savedPC : (saved c.cpu).pc = base + 32#64 := by
    rw [c.saved_effect]
    change (c.cpu.pc + 28#64) + 4#64 = _
    rw [c.entry, BitVec.add_assoc]
    rfl
  obtain ⟨_, saveRun⟩ := fragment_replay decodes.1 (by simpa using c.entry) c.encoder savedRunning
  have savedCode := saveRun.keeps_code (checkStraightLine_permitted decodes.1) c.encoder
  have args := powerEntry_arguments c
  have branch := linkedBranch_effect (powerPrepared c.cpu) powerDisplacement
  have entryLive : (powerEntry c.cpu).status = .Running := args.live.trans c.live
  have siteRunning : (powerPrepared c.cpu).status = .Running := branch.status.symm.trans entryLive
  have sitePC : (powerPrepared c.cpu).pc = base + 52#64 := by
    have pc : (powerPrepared c.cpu).pc + powerDisplacement = c.cpu.pc + 944#64 :=
      branch.target.symm.trans args.pc
    rw [c.entry] at pc
    change (powerPrepared c.cpu).pc + 892#64 = base + 944#64 at pc
    bv_omega
  obtain ⟨_, argsRun⟩ := fragment_replay decodes.2.1 savedPC savedCode siteRunning
  have preparedCode := argsRun.keeps_code (checkStraightLine_permitted decodes.2.1) savedCode
  have callRun := linkedBranch_replays instructions base (powerPrepared c.cpu) 52 powerDisplacement
    (by decide) decodes.2.2.1 sitePC preparedCode siteRunning
  exact ⟨_, _, saveRun, argsRun, callRun, savedPC, sitePC⟩

theorem wrapperPowerPrefix {base : Word} (c : Invocation base) :
    ∃ seen, Replay (image base) c.cpu (prologue ++ powerArgs ++ [.bl powerDisplacement]) seen
      (powerEntry c.cpu) := by
  obtain ⟨_, _, saveRun, argsRun, callRun, _, _⟩ := wrapperPowerParts c
  exact ⟨_, (saveRun.append argsRun).append callRun⟩

theorem executePowerChild {base : Word} (c : Invocation base)
    (env : (childPower c).Environment) :
    ∃ out seen, LinkedSchedule (Crypto.Ed25519.FePow.ARM64.imageAt (powerRegion base).base)
      env 0 (powerEntry c.cpu) seen out ∧
      seen.length ≤ Crypto.Ed25519.FePow.ARM64.instructionBound ∧
      Crypto.Ed25519.FePow.ARM64.ScheduledResult (childPower c) out ∧
      ∀ event ∈ seen, CallAccess
        (Crypto.Ed25519.FePow.ARM64.borrow (powerRegion base).base (powerEntry c.cpu))
        (observedAccessEvent event) := by
  exact Crypto.Ed25519.FePow.ARM64.ambient_result (childPower c) env

end Crypto.Ed25519.PointEncode.ARM64
