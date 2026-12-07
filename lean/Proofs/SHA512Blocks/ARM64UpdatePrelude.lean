import Proofs.SHA512Blocks.ARM64UpdateDispatch
import Proofs.SHA512Blocks.ARM64SeedUpdate

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enter_code enteredState)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (FinalReplay updateFrontCodeAt updateShortCodeAt)

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.update

def updateGate (s : Arm64.State) := runDecoded (updateShortCodeAt 28#64) (updateFront s)

structure UpdatePreludeGrants (s : Arm64.State) (length : Word) : Prop where
  aligned : s.spAligned = true
  bottom : (s.sp - 112#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, s.mem.canWrite (s.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  front : Crypto.SHA512OneShot.ARM64.UpdateFrontGrants (updatePushed s) length

private theorem front_checked : checkStraightLine update 28 (updateFrontCodeAt 88#64) = true := by decide +kernel
private theorem gate_checked : checkStraightLine update 148 (updateShortCodeAt 28#64) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem updatePrelude_replays {base length : Word} (s : Arm64.State) (rights : UpdatePreludeGrants s length)
    (entry : s.pc = base) (code : (update base).CodeLoaded s.mem) (live : s.status = .Running) :
    FinalReplay bytes base s (updateGate s) ∧
      (updateGate s).pc = base + (if length >>> 7 = 0#64 then 180#64 else 156#64) ∧
      (updateGate s).readReg64 .x2 = length >>> 7 ∧
      (updateGate s).status = .Running := by
  have pushed : updatePushed s = enteredState s 112#64 := enter_code s _ rights.aligned rights.bottom rights.save
  have pushedLive : (updatePushed s).status = .Running :=
    (congrArg Arm64.State.status pushed).trans live
  have pushedPC : (updatePushed s).pc = base + 28#64 :=
    (congrArg Arm64.State.pc pushed).trans (congrArg (· + 28#64) entry)
  have begin := FinalReplay.fragment update_frame.1 (by simpa using entry) code pushedLive
  have front := Crypto.SHA512OneShot.ARM64.updateFront_effect_at (updatePushed s) length rights.front 88#64
  have frontLive := front.status.trans pushedLive
  have frontReplay := begin.trans (FinalReplay.fragment front_checked pushedPC (begin.keepCode code) frontLive)
  have frontPC : (updateFront s).pc = base + 148#64 := by
    rw [show (updateFront s).pc = _ from front.pc, pushedPC, BitVec.add_assoc]
    rfl
  have frontCount : (updateFront s).readReg64 .x21 = length := front.count
  have gate := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (updateFront s) 28#64
  have gateLive := gate.status.trans frontLive
  have gatePC : (updateGate s).pc = base + (if length >>> 7 = 0#64 then 180#64 else 156#64) := by
    rw [show (updateGate s).pc = _ from gate.cursor, frontCount, frontPC]
    split <;> rw [BitVec.add_assoc] <;> rfl
  exact ⟨frontReplay.trans (FinalReplay.fragment gate_checked frontPC (frontReplay.keepCode code) gateLive),
    gatePC, gate.count.trans (congrArg (fun x : Word => x >>> (7 : Nat)) frontCount), gateLive⟩

end Crypto.SHA512Blocks.ARM64.Caller
