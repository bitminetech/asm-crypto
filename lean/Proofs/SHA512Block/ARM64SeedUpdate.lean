import Proofs.SHA512Block.ARM64SeedUpdateReplay

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

def updateSaved (s : Arm64.State) := runDecoded SeedRoutine.update.save s
def updateFrontDone (s : Arm64.State) := runDecoded updateFrontCode (updateSaved s)
def updateShortDone (s : Arm64.State) := runDecoded updateShortCode (updateFrontDone s)
def updateCopyStart (s : Arm64.State) := runDecoded updateTailArgsCode (updateShortDone s)
def updateCopied (s : Arm64.State) := copySeedBuffer (updateCopyStart s)
def seedStatusZero : List Arm64.Instr := [.moveWide .W64 .MOVZ .x0 0#16 0]
def updateReturning (s : Arm64.State) := runDecoded seedStatusZero (updateCopied s)
def updateReturned (s : Arm64.State) := runDecoded SeedRoutine.update.restore (updateReturning s)

structure SeedUpdatePlacement (s : Arm64.State) : Prop where
  prologue : SeedFrameGrants s
  front : UpdateFrontGrants (updateSaved s)
  copy : SeedCopyGrants (updateCopyStart s)
  epilogue : SeedFrameReturn .update s (updateReturning s)

private theorem savedPC (s : Arm64.State) (placement : SeedFrameGrants s) :
    (updateSaved s).pc = s.pc + 28#64 := by
  unfold updateSaved SeedRoutine.save
  rw [Crypto.HMACSHA256.ARM64.enter_code s _ placement.aligned placement.bottom placement.write]
  rfl

private theorem shortControl (s : Arm64.State) (ready : s.readReg64 .x21 = 32#64) :
    let out := runDecoded updateShortCode s
    out.pc = s.pc + 24#64 ∧ out.status = s.status := by
  have length : s.regs.regs 21#5 = 32#64 := ready
  have gate : Arm64.evalBitfield .W64 .UBFM 0#64 32#64 7 63 = 0#64 := by decide +kernel
  simp (config := {decide := true}) [updateShortCode, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, length, gate, BitVec.add_assoc]

private theorem copy_status (s : Arm64.State) (placement : SeedCopyGrants s) :
    (copySeedBuffer s).status = s.status :=
  (seedCopyTest_effect (seedCopyPrefix s 32)).status.trans (seedCopyPrefix_effect s placement 32 (by decide)).status

private theorem zeroStatus_effect (s : Arm64.State) :
    let out := runDecoded seedStatusZero s
    out.readReg64 .x0 = 0#64 ∧ out.pc = s.pc + 4#64 ∧ out.status = s.status ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [seedStatusZero, runDecoded, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem status_checked : checkStraightLine SeedRoutine.update.image 192 seedStatusZero = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedUpdate_replays (base : Word) (s : Arm64.State) (inv : SeedUpdatePlacement s)
    (entry : s.pc = base) (loaded : (SeedRoutine.update.image base).CodeLoaded s.mem) (live : s.status = .Running) :
    UpdatePath base s (updateReturned s) := by
  have frame := seedFrame_enter .update s inv.prologue
  have front := updateFront_effect (updateSaved s) inv.front
  have short := shortControl (updateFrontDone s) front.count
  have tail := updateTail_effect (updateFrontDone s) front.count
  have p0 : UpdatePath base s (updateSaved s) := UpdatePath.fragment (seedFrames_decodes .update).1
      (by simpa using entry) loaded (frame.status.trans live)
  have pc1 : (updateSaved s).pc = base + 28#64 := by rw [savedPC s inv.prologue, entry]
  have p1 := UpdatePath.fragment updateSetup_decodes.1 pc1 (p0.keepCode loaded)
    (front.status.trans (frame.status.trans live))
  have step1 := p0.trans p1
  have pc2 : (updateFrontDone s).pc = base + 140#64 := by rw [show (updateFrontDone s).pc = _ from front.pc, pc1, BitVec.add_assoc]; rfl
  have p2 := UpdatePath.fragment updateSetup_decodes.2.1 pc2 (step1.keepCode loaded)
    (short.2.trans (front.status.trans (frame.status.trans live)))
  have step2 := step1.trans p2
  have pc3 : (updateShortDone s).pc = base + 164#64 := by rw [show (updateShortDone s).pc = _ from short.1, pc2, BitVec.add_assoc]; rfl
  have copying : (updateCopyStart s).status = .Running := tail.status.trans (front.status.trans (frame.status.trans live))
  have p3 := UpdatePath.fragment updateSetup_decodes.2.2 pc3 (step2.keepCode loaded) copying
  have step3 := step2.trans p3
  have pc4 : (updateCopyStart s).pc = base + 172#64 := by rw [show (updateCopyStart s).pc = _ from tail.pc, pc2, BitVec.add_assoc]; rfl
  have body := copySeedBuffer_replays base (updateCopyStart s) pc4 (step3.keepCode loaded) copying inv.copy
  have step4 := step3.trans body
  have pc5 : (updateCopied s).pc = base + 192#64 := by
    rw [show (updateCopied s).pc = _ from (copySeedBuffer_data _ inv.copy).1, pc4, BitVec.add_assoc]
    rfl
  have status := zeroStatus_effect (updateCopied s)
  have post := UpdatePath.fragment status_checked pc5 (step4.keepCode loaded)
    (status.2.2.1.trans ((copy_status _ inv.copy).trans copying))
  have step5 := step4.trans post
  have finalFrame := seedFrame_leave .update s (updateReturning s) inv.epilogue
  have pc6 : (updateReturning s).pc = base + 196#64 := by rw [show (updateReturning s).pc = _ from status.2.1, pc5, BitVec.add_assoc]; rfl
  exact step5.trans (UpdatePath.fragment (seedFrames_decodes .update).2 pc6 (step5.keepCode loaded)
    (finalFrame.status.trans live))

end Crypto.SHA512Block.ARM64
