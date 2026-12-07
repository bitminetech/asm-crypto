import Proofs.SHA512Blocks.ARM64CallerHandoff
import Proofs.SHA512OneShot.ARM64TailCopyTrace
import Proofs.SHA512OneShot.ARM64UpdateControl
import Proofs.SHA512Block.ARM64FinalFrameEffects
import Proofs.SHA512Block.ARM64FinalCodeReplay

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (FinalReplay SeedFrameRestored restoreFromWords seedCopyTest seedCopyByte seedCopyTest_effect
  seedStatusZero updateTailArgsCode)
open Crypto.SHA512OneShot.ARM64 (CopyGrants TailArguments copyBuffer seedCopyCode copy_tracePublic_at copyBuffer_data copyPrefix copyPrefix_effect tailArguments_effect)

private theorem tailArgs_checked : checkStraightLine update 180 updateTailArgsCode = true := by decide +kernel

theorem updateTailArguments {base : Word} (s : Arm64.State) (pc : s.pc = base + 180#64)
    (text : (update base).CodeLoaded s.mem) (live : s.status = .Running) :
    let tail := runDecoded updateTailArgsCode s
    FinalReplay Crypto.SHA512CallerRebindImage.ARM64.update base s tail ∧
      TailArguments s tail ∧ tail.pc = base + 188#64 ∧ tail.status = .Running := by
  have effect := tailArguments_effect s
  have running := effect.status.trans live
  refine ⟨FinalReplay.fragment tailArgs_checked pc text running, effect, ?_, running⟩
  rw [effect.cursor, pc, BitVec.add_assoc]
  rfl

private theorem loopTest_checked : checkStraightLine update 188 seedCopyTest = true := by decide +kernel
private theorem loopBody_checked : checkStraightLine update 192 seedCopyByte = true := by decide +kernel

theorem updateTail_tracePublic {base : Word} {s t : Arm64.State} (length : Nat)
    (a : CopyGrants s length) (b : CopyGrants t length)
    (pcS : s.pc = base + 188#64) (pcT : t.pc = base + 188#64)
    (textS : (update base).CodeLoaded s.mem) (textT : (update base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x20 = t.readReg64 .x20)
    (dst : s.readReg64 .x11 = t.readReg64 .x11) :
    ∃ events, Replay (update base) s (seedCopyCode length ++ seedCopyTest) events (copyBuffer s length) ∧
      Replay (update base) t (seedCopyCode length ++ seedCopyTest) events (copyBuffer t length) :=
  copy_tracePublic_at loopTest_checked loopBody_checked length a b pcS pcT textS textT liveS liveT sp src dst

def updateCopied (s : Arm64.State) (length : Nat) := copyBuffer (runDecoded updateTailArgsCode s) length
def updateReady (s : Arm64.State) (length : Nat) := runDecoded seedStatusZero (updateCopied s length)
def updateReturned (s : Arm64.State) (length : Nat) := runDecoded (restoreCode 112#64) (updateReady s length)

structure UpdateTailGrants (entry tail : Arm64.State) (length : Nat) : Prop where
  copy : CopyGrants (runDecoded updateTailArgsCode tail) length
  bottom : (entry.sp - 112#64) &&& 15#64 = 0#64
  stack : (updateReady tail length).sp = entry.sp - 112#64
  read : ∀ i : Fin 12, (updateReady tail length).mem.canRead
    (entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  words : ∀ i : Fin 12, (updateReady tail length).mem.read64
    (entry.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) = entry.readReg64 (savedRegister i.val)

private theorem updateSuccess_checked : checkStraightLine update 208 seedStatusZero = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem updateTail_replays {base : Word} (entry tail : Arm64.State) (length : Nat)
    (g : UpdateTailGrants entry tail length) (pc : tail.pc = base + 180#64)
    (text : (update base).CodeLoaded tail.mem) (live : tail.status = .Running)
    (entryLive : entry.status = .Running) :
    FinalReplay Crypto.SHA512CallerRebindImage.ARM64.update base tail (updateReturned tail length) ∧
      SeedFrameRestored entry (updateReady tail length) (updateReturned tail length) := by
  let copy := runDecoded updateTailArgsCode tail
  obtain ⟨args, _, copyPC, copyLive⟩ := updateTailArguments tail pc text live
  have copyText := args.keepCode text
  obtain ⟨es, copied, _⟩ :=
    updateTail_tracePublic length g.copy g.copy copyPC copyPC copyText copyText copyLive copyLive rfl rfl rfl
  have safe : (seedCopyCode length ++ seedCopyTest).all Crypto.Poly1305.ARM64.localInstruction = true := by
    simp only [List.all_append, Crypto.SHA512OneShot.ARM64.seedCopyCode_local, Bool.true_and]
    decide +kernel
  have replay : FinalReplay Crypto.SHA512CallerRebindImage.ARM64.update base copy (updateCopied tail length) :=
    ⟨_, es, copied, safe⟩
  have copiedPC : (updateCopied tail length).pc = base + 208#64 := by
    have out := (copyBuffer_data copy length g.copy).1
    rw [show (updateCopied tail length).pc = _ from out, show copy.pc = _ from copyPC, BitVec.add_assoc]
    rfl
  have copiedStatus : (updateCopied tail length).status = .Running := by
    have body := copyPrefix_effect copy length g.copy length (Nat.le_refl length)
    have last := (seedCopyTest_effect (copyPrefix copy length)).status
    exact last.trans (body.status.trans copyLive)
  have readyStatus : (updateReady tail length).status = .Running := copiedStatus
  have readyPC : (updateReady tail length).pc = base + 212#64 := by
    change (updateCopied tail length).pc + 4#64 = _
    rw [copiedPC, BitVec.add_assoc]
    rfl
  have begin := args.trans replay
  have check := begin.trans (FinalReplay.fragment updateSuccess_checked copiedPC (begin.keepCode text) readyStatus)
  have frame := restoreFromWords entry (updateReady tail length) 112#64 g.bottom g.stack g.read g.words
    (readyStatus.trans entryLive.symm)
  exact ⟨check.trans (FinalReplay.fragment update_frame.2 readyPC (check.keepCode text)
    (frame.status.trans entryLive)), frame⟩

end Crypto.SHA512Blocks.ARM64.Caller
