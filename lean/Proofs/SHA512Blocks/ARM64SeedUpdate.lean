import Proofs.SHA512Blocks.ARM64CallerHandoff
import Proofs.SHA512Block.ARM64FinalFrameEffects
import Proofs.SHA512Block.ARM64SeedUpdateReplay

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode enteredState enter_code savedRegister)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.update

def updatePushed (s : Arm64.State) := runDecoded (saveCode 112#64) s
def updateFront (s : Arm64.State) := runDecoded (updateFrontCodeAt 88#64) (updatePushed s)
def updateTail (s : Arm64.State) := runDecoded (updateShortCodeAt 28#64) (updateFront s)
def updateCopy (s : Arm64.State) := runDecoded updateTailArgsCode (updateTail s)
def updateClosing (s : Arm64.State) := finalReturning (copySeedBuffer (updateCopy s))
def updateDone (s : Arm64.State) := runDecoded (restoreCode 112#64) (updateClosing s)

private theorem front_check : checkStraightLine update 28 (updateFrontCodeAt 88#64) = true := by decide +kernel
private theorem short_check : checkStraightLine update 148 (updateShortCodeAt 28#64) = true := by decide +kernel
private theorem args_check : checkStraightLine update 180 updateTailArgsCode = true := by decide +kernel
private theorem test_check : checkStraightLine update 188 seedCopyTest = true := by decide +kernel
private theorem copy_check : checkStraightLine update 192 seedCopyByte = true := by decide +kernel
private theorem status_check : checkStraightLine update 208 seedStatusZero = true := by decide +kernel

structure UpdateFixedPlacement (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  bottom : (s.sp - 112#64) &&& 15#64 = 0#64
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  front : UpdateFrontGrants (updatePushed s)
  copy : SeedCopyGrants (updateCopy s)
  stack : (updateClosing s).sp = s.sp - 112#64
  read : ∀ i : Fin 12, (updateClosing s).mem.canRead (s.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  words : ∀ i : Fin 12, (updateClosing s).mem.read64 (s.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (savedRegister i.val)

private theorem shortGate (s : Arm64.State) (ready : s.readReg64 .x21 = 32#64) :
    let t := runDecoded (updateShortCodeAt 28#64) s
    t.pc = s.pc + 32#64 ∧ t.status = s.status := by
  have length : s.regs.regs 21#5 = 32#64 := ready
  have gate : Arm64.evalBitfield .W64 .UBFM 0#64 32#64 7 63 = 0#64 := by decide +kernel
  simp (config := {decide := true}) [updateShortCodeAt, updateShortCode, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, length, gate, BitVec.add_assoc]

private theorem zero_view (s : Arm64.State) : (finalReturning s).pc = s.pc + 4#64 ∧
    (finalReturning s).status = s.status := ⟨rfl, rfl⟩

set_option maxRecDepth 8192 in
theorem fixedUpdate_replays {base : Word} (s : Arm64.State) (inv : UpdateFixedPlacement s)
    (pc : s.pc = base) (loaded : (update base).CodeLoaded s.mem) (live : s.status = .Running) :
    FinalReplay bytes base s (updateDone s) ∧ SeedFrameRestored s (updateClosing s) (updateDone s) := by
  have saved : updatePushed s = enteredState s 112#64 := enter_code s _ inv.aligned inv.bottom inv.write
  have savedStatus : (updatePushed s).status = s.status :=
    (congrArg Arm64.State.status saved).trans (show (enteredState s 112#64).status = s.status from rfl)
  have pushedLive : (updatePushed s).status = .Running := savedStatus.trans live
  have p0 := FinalReplay.fragment update_frame.1 (by simpa using pc) loaded pushedLive
  have p1pc : (updatePushed s).pc = base + 28#64 :=
    (congrArg Arm64.State.pc saved).trans (congrArg (· + 28#64) pc)
  have front := updateFront_effect_at (updatePushed s) inv.front 88#64
  have frontLive := front.status.trans pushedLive
  have p1 := p0.trans (FinalReplay.fragment front_check p1pc (p0.keepCode loaded) frontLive)
  have p2pc : (updateFront s).pc = base + 148#64 := by
    rw [show (updateFront s).pc = _ from front.pc, p1pc, BitVec.add_assoc]
    rfl
  have short := shortGate (updateFront s) front.count
  have p2 := p1.trans (FinalReplay.fragment short_check p2pc (p1.keepCode loaded) (short.2.trans frontLive))
  have p3pc : (updateTail s).pc = base + 180#64 := by
    rw [show (updateTail s).pc = _ from short.1, p2pc, BitVec.add_assoc]
    rfl
  have args := updateTail_effect_at (updateFront s) front.count 28#64
  have copyLive := args.status.trans frontLive
  have p3 := p2.trans (FinalReplay.fragment args_check p3pc (p2.keepCode loaded) copyLive)
  have p4pc : (updateCopy s).pc = base + 188#64 := by
    rw [show (updateCopy s).pc = _ from args.pc, p2pc, BitVec.add_assoc]
    rfl
  have p4 := p3.trans (copySeedBuffer_replays_at test_check copy_check base _
    p4pc (p3.keepCode loaded) copyLive inv.copy)
  have copyPC : (copySeedBuffer (updateCopy s)).pc = base + 208#64 := by
    rw [(copySeedBuffer_data _ inv.copy).1, p4pc, BitVec.add_assoc]
    rfl
  have copyDone := seedCopyPrefix_effect (updateCopy s) inv.copy 32 (by decide)
  have copyEnd := seedCopyTest_effect (seedCopyPrefix (updateCopy s) 32)
  have close := zero_view (copySeedBuffer (updateCopy s))
  have closeStatus := close.2.trans (copyEnd.status.trans (copyDone.status.trans args.status))
  have overallStatus : (updateClosing s).status = s.status :=
    closeStatus.trans (front.status.trans savedStatus)
  have p5 := p4.trans (FinalReplay.fragment status_check copyPC (p4.keepCode loaded) (overallStatus.trans live))
  have tailPC : (updateClosing s).pc = base + 212#64 := by
    rw [show (updateClosing s).pc = _ from close.1, copyPC, BitVec.add_assoc]
    rfl
  have restored := restoreFromWords s (updateClosing s) 112#64 inv.bottom inv.stack inv.read inv.words overallStatus
  exact ⟨p5.trans (FinalReplay.fragment update_frame.2 tailPC (p5.keepCode loaded) (restored.status.trans live)), restored⟩

end Crypto.SHA512Blocks.ARM64.Caller
